/- GID: D5/S3/Geometry/AngularReadouts/AxialAddressMinimax
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/AxialAddressMinimax
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp angular separation under a total-variation budget on native gate weights. -/
import D5.S3.Geometry.AngularReadouts.PairedRouteReference
import D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Geometry.AngularReadouts.AxialAddressMinimax

/-- Scalar-first real quaternion coordinates. -/
structure Four where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Four.inner (q h : Four) : ℝ := q.a*h.a+q.b*h.b+q.c*h.c+q.d*h.d
def Four.square (h : Four) : ℝ := h.a^2+h.b^2+h.c^2+h.d^2
private def toQuaternion (q : Four) : Quaternion ℝ := ⟨q.a,q.b,q.c,q.d⟩
private def ofQuaternion (q : Quaternion ℝ) : Four := ⟨q.re,q.imI,q.imJ,q.imK⟩

def Four.conj (q : Four) : Four := ofQuaternion (star (toQuaternion q))
def Four.ham (q v : Four) : Four := ofQuaternion (toQuaternion q * toQuaternion v)

private theorem conj_coords (q : Four) : q.conj = ⟨q.a,-q.b,-q.c,-q.d⟩ := by
  unfold Four.conj ofQuaternion toQuaternion
  congr 1
  simp

private theorem ham_coords (q v : Four) : q.ham v =
  ⟨q.a*v.a-q.b*v.b-q.c*v.c-q.d*v.d, q.a*v.b+q.b*v.a+q.c*v.d-q.d*v.c,
   q.a*v.c-q.b*v.d+q.c*v.a+q.d*v.b, q.a*v.d+q.b*v.c-q.c*v.b+q.d*v.a⟩ := by
  unfold Four.ham ofQuaternion toQuaternion
  congr 1 <;> simp <;> ring

private def trigram : Fin 8 → D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment.Address :=
  ![(true,true,true),(true,true,false),(true,false,true),(true,false,false),
    (false,true,true),(false,true,false),(false,false,true),(false,false,false)]

/-- The plus-first address selects twice the corresponding native Hurwitz unit. -/
def gate (i : Fin 8) : Four :=
  ofQuaternion ((2 : ℝ) • D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment.unit (trigram i))

private theorem gate_coords : gate = ![⟨1,1,1,1⟩,⟨1,1,1,-1⟩,⟨1,1,-1,1⟩,⟨1,1,-1,-1⟩,
    ⟨1,-1,1,1⟩,⟨1,-1,1,-1⟩,⟨1,-1,-1,1⟩,⟨1,-1,-1,-1⟩] := by
  funext i
  fin_cases i <;> norm_num [gate, ofQuaternion, trigram,
    D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment.unit,
    D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment.sign]

def evenGate : Fin 8 → Bool := ![true,false,false,true,false,true,true,false]
abbrev Address := Fin 8 × Fin 8
def pos (w : Address) : Bool := evenGate w.1 == evenGate w.2
def normFactor (t : ℝ) : ℝ := 1+t^2
def shape (t : ℝ) : ℝ := t^2/(normFactor t)^2
def transported (t : ℝ) (w : Address) : Four :=
  ((gate w.1).ham ⟨1,t,0,0⟩).ham (gate w.2).conj
def numerator (t : ℝ) (w : Address) (h : Four) : ℝ :=
  let z := (transported t w).inner h
  let ns := normFactor t*h.square
  64*ns^2 + 12*ns*z^2 - z^4

/-- The mixed meter applied to the squared normalized physical overlap. A zero reference
has no direction and is assigned the value zero. -/
def click (t : ℝ) (w : Address) (h : Four) : ℝ :=
  let q := transported t w
  if h.square = 0 then 0 else PairedRouteReference.meter (q.square*h.square/16) (q.inner h)

private theorem transported_square (t : ℝ) (w : Address) :
    (transported t w).square = 16*normFactor t := by
  rcases w with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [transported,Four.square,ham_coords,conj_coords,gate_coords,normFactor] <;> ring

private theorem click_fraction (t : ℝ) (w : Address) (h : Four) :
    click t w h = numerator t w h / (120*(normFactor t*h.square)^2) := by
  by_cases zero : h.square = 0
  · simp [click,zero]
  · have nz : normFactor t ≠ 0 := ne_of_gt (by unfold normFactor; positivity)
    simp only [click,zero,ite_false,transported_square]
    unfold numerator PairedRouteReference.meter
    field_simp
    ring

def parityWeight (α : ℝ) (w : Address) : ℝ := (if pos w then α else 1-α) / 32

private def axes : Fin 4 → Four := ![⟨1,0,0,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩]
private def diagonals : Fin 4 → Four := ![⟨1,1,0,0⟩,⟨1,-1,0,0⟩,⟨0,0,1,1⟩,⟨0,0,1,-1⟩]

private theorem norm_pos (t : ℝ) : 0 < normFactor t := by dsimp [normFactor]; positivity

/-- Contrast between four diagonal directions and the four coordinate axes. -/
def contrast (f : Four → ℝ) : ℝ :=
  (∑ i, f (diagonals i) - ∑ i, f (axes i)) / 4

private def quarticContrast (q : Four) : ℝ :=
  q.a^4+q.b^4+q.c^4+q.d^4 - 6*(q.a^2*q.b^2+q.c^2*q.d^2)

private theorem contrast_quartic (t : ℝ) (w : Address) :
    contrast (click t w) = quarticContrast (transported t w)/(960*(normFactor t)^2) := by
  have hn := (norm_pos t).ne'
  simp [contrast,Fin.sum_univ_four,click_fraction,numerator,Four.inner,Four.square,axes,diagonals,quarticContrast]
  field_simp
  ring

set_option maxHeartbeats 4000000 in
private theorem gate_quartic (t : ℝ) (w : Address) :
    quarticContrast (transported t w) =
      ((if pos w then (384:ℝ) else 0)-128)*(1+t^2)^2-512*t^2 := by
  rcases w with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [transported,quarticContrast,ham_coords,conj_coords,gate_coords,pos,evenGate] <;> ring

private theorem gate_contrast (t : ℝ) (w : Address) :
    contrast (click t w) = (if pos w then (2/5:ℝ) else 0) - 2/15 - 8/15*shape t := by
  rw [contrast_quartic,gate_quartic]
  have hn : 0 < 1+t^2 := by positivity
  unfold normFactor shape normFactor
  split <;> field_simp <;> ring


private def fourthSum (h : Four) : ℝ := h.a^4+h.b^4+h.c^4+h.d^4
private def paired (h : Four) : ℝ := h.a^2*h.b^2+h.c^2*h.d^2
private def crossed (h : Four) : ℝ := (h.a^2+h.b^2)*(h.c^2+h.d^2)

private def angular (α v : ℝ) (h : Four) : ℝ :=
  (3*α-1)*(1-4*v)*fourthSum h + (-2*(3*α-1)+24*(1-α)*v)*paired h +
    (-2*(3*α-1)+(48*α-24)*v)*crossed h

private def angularNumerator (α t : ℝ) (h : Four) : ℝ :=
  (3*α-1)*((normFactor t)^2-4*t^2)*fourthSum h +
    (-2*(3*α-1)*(normFactor t)^2+24*(1-α)*t^2)*paired h +
    (-2*(3*α-1)*(normFactor t)^2+(48*α-24)*t^2)*crossed h

private theorem angular_clear (α t : ℝ) (h : Four) :
    angularNumerator α t h = (normFactor t)^2*angular α (shape t) h := by
  have hn := (norm_pos t).ne'
  unfold angularNumerator angular shape
  field_simp

/-- Actual expected click probability for a labeled address distribution. -/
def readout (P : Address → ℝ) (t : ℝ) (h : Four) : ℝ :=
  ∑ w, P w * click t w h

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4000 in
private theorem parity_numerator (t α : ℝ) (h : Four) :
    (∑ w : Address, (if pos w then α else 1-α)*numerator t w h) =
      32*(80*(normFactor t*h.square)^2-16*angularNumerator α t h) := by
  rw [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_succ, pos, evenGate, gate_coords, numerator, transported, ham_coords,
    conj_coords, Four.inner, Four.square, normFactor, angularNumerator, fourthSum, paired, crossed]
  ring

private theorem parity_readout (t α : ℝ) (h : Four) (hh : 0 < h.square) :
    readout (parityWeight α) t h = 2/3 - (2/15)*angular α (shape t) h / h.square^2 := by
  have hn := (norm_pos t).ne'
  have hs := hh.ne'
  unfold readout parityWeight
  simp_rw [click_fraction]
  simp_rw [div_mul_div_comm]
  rw [← Finset.sum_div,parity_numerator,angular_clear]
  field_simp
  ring

def Probability (P : Address → ℝ) : Prop := (∀ w, 0 ≤ P w) ∧ ∑ w, P w = 1
def drift (P Q : Address → ℝ) : ℝ := (∑ w, |P w-Q w|)/2
def threshold (t s : ℝ) : ℝ := (4/3)*|shape t-shape s|

private def mass (P : Address → ℝ) : ℝ := ∑ w, if pos w then P w else 0

private theorem mass_drift (P Q : Address → ℝ) (p : Probability P) (q : Probability Q) :
    |mass P-mass Q| ≤ drift P Q := by
  let sig (w : Address) := if pos w then (1:ℝ) else -1
  have id (U : Address → ℝ) (u : Probability U) :
      ∑ w, sig w*U w = 2*mass U-1 := by
    unfold mass
    rw [← u.2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    dsimp [sig]
    split <;> ring
  have eq : ∑ w, sig w*(P w-Q w) = 2*(mass P-mass Q) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,id P p,id Q q]
    ring
  have ab (w : Address) : |sig w*(P w-Q w)| = |P w-Q w| := by
    dsimp [sig]
    split <;> simp [abs_sub_comm]
  have bound := Finset.abs_sum_le_sum_abs (fun w => sig w*(P w-Q w)) Finset.univ
  simp only [eq,ab,abs_mul] at bound
  norm_num at bound
  unfold drift
  linarith

private theorem readout_contrast (P : Address → ℝ) (p : Probability P) (t : ℝ) :
    contrast (readout P t) = (2/5)*mass P - 2/15 - (8/15)*shape t := by
  have linear : contrast (readout P t) = ∑ w, P w*contrast (click t w) := by
    unfold readout contrast
    rw [Finset.sum_comm, Finset.sum_comm (s:=Finset.univ (α:=Fin 4)) (t:=Finset.univ (α:=Address))]
    rw [← Finset.sum_sub_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro w _
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [linear]
  simp_rw [gate_contrast,mul_sub]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,p.2]
  have ma : (∑ w, P w*(if pos w then (2/5:ℝ) else 0)) = (2/5)*mass P := by
    unfold mass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    split <;> ring
  rw [ma]
  ring

private theorem contrast_bound (f g : Four → ℝ) (e : ℝ)
    (b : ∀ h : Four, 0 < h.square → |f h-g h| ≤ e) : |contrast f-contrast g| ≤ 2*e := by
  have lo (i : Fin 4) := abs_le.mp (b (diagonals i) (by fin_cases i <;> norm_num [diagonals,Four.square]))
  have hi (i : Fin 4) := abs_le.mp (b (axes i) (by fin_cases i <;> norm_num [axes,Four.square]))
  unfold contrast
  simp only [Fin.sum_univ_four]
  apply abs_le.mpr
  constructor <;> linarith [(lo 0).1,(lo 0).2,(lo 1).1,(lo 1).2,(lo 2).1,(lo 2).2,
    (lo 3).1,(lo 3).2,(hi 0).1,(hi 0).2,(hi 1).1,(hi 1).2,(hi 2).1,(hi 2).2,(hi 3).1,(hi 3).2]

/-- Feasibility at a given drift budget and a given uniform physical click tolerance. -/
def Feasible (t s d e : ℝ) : Prop :=
  ∃ P Q : Address → ℝ, Probability P ∧ Probability Q ∧ drift P Q ≤ d ∧
    ∀ h : Four, 0 < h.square → |readout P t h-readout Q s h| ≤ e

private theorem lower_bound (t s d e : ℝ) (admitted : Feasible t s d e) :
    max (threshold t s-d) 0/5 ≤ e := by
  obtain ⟨P,Q,p,q,hd,b⟩ := admitted
  have cb := contrast_bound _ _ e b
  rw [readout_contrast P p,readout_contrast Q q] at cb
  have cd := abs_le.mp cb
  have dm := abs_le.mp ((mass_drift P Q p q).trans hd)
  have nonneg := (abs_nonneg _).trans (b (axes 0) (by norm_num [axes,Four.square]))
  unfold threshold
  apply (div_le_iff₀ (by norm_num)).mpr
  apply max_le _ (by linarith)
  rcases le_total (shape t) (shape s) with hs|hs
  · rw [abs_of_nonpos (sub_nonpos.mpr hs)]
    linarith [cd.2,dm.1]
  · rw [abs_of_nonneg (sub_nonneg.mpr hs)]
    linarith [cd.1,dm.2]

private theorem parity_probability (α : ℝ) (ha : 0 ≤ α) (hb : α ≤ 1) :
    Probability (parityWeight α) := by
  constructor
  · intro w
    unfold parityWeight
    split <;> linarith
  · rw [Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_succ,parityWeight,pos,evenGate]
    ring

private theorem parity_drift (α β : ℝ) :
    drift (parityWeight α) (parityWeight β) = |α-β| := by
  have each (w : Address) : |parityWeight α w-parityWeight β w| = |α-β|/32 := by
    unfold parityWeight
    rw [← sub_div,abs_div]
    split <;> norm_num [abs_sub_comm]
  unfold drift
  simp only [each,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  ring

private theorem shape_range (t : ℝ) : 0 ≤ shape t ∧ shape t ≤ 1/4 := by
  have hn := norm_pos t
  unfold shape
  constructor
  · positivity
  · apply (div_le_iff₀ (sq_pos_of_pos hn)).mpr
    dsimp [normFactor]
    nlinarith [sq_nonneg (t^2-1)]

private def blend (l x : ℝ) : ℝ := (1-l)/2 + l*(2-4*x)/3

private theorem blend_range (l x : ℝ) (hl : 0 ≤ l) (hu : l ≤ 1)
    (hx : 0 ≤ x) (hv : x ≤ 1/4) : 0 ≤ blend l x ∧ blend l x ≤ 1 := by
  unfold blend
  constructor <;> nlinarith [mul_nonneg hl hx,mul_nonneg hl (sub_nonneg.mpr hv)]

private theorem blend_drift (t s l : ℝ) (hl : 0 ≤ l) :
    drift (parityWeight (blend l (shape s))) (parityWeight (blend l (shape t))) =
      l*threshold t s := by
  rw [parity_drift]
  have eq : blend l (shape s)-blend l (shape t) = (l*(4/3))*(shape t-shape s) := by
    unfold blend
    ring
  rw [eq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ l*(4/3:ℝ))]
  unfold threshold
  ring

private theorem angular_envelope (h : Four) :
    |(-2)*h.square^2+4*crossed h+16*paired h| ≤ 2*h.square^2 := by
  dsimp [Four.square,crossed,paired]
  apply abs_le.mpr
  constructor
  · nlinarith [mul_nonneg (sq_nonneg h.a) (sq_nonneg h.b),
      mul_nonneg (sq_nonneg h.c) (sq_nonneg h.d),
      mul_nonneg (by positivity : 0≤h.a^2+h.b^2) (by positivity : 0≤h.c^2+h.d^2)]
  · nlinarith [sq_nonneg (h.a^2-h.b^2), sq_nonneg (h.c^2-h.d^2),
      mul_nonneg (by positivity : 0≤h.a^2+h.b^2) (by positivity : 0≤h.c^2+h.d^2)]

private theorem blend_readout (t s l : ℝ) (h : Four) (hh : 0 < h.square)
    (hl : l ≤ 1) :
    |readout (parityWeight (blend l (shape s))) t h -
      readout (parityWeight (blend l (shape t))) s h| ≤ (1-l)*threshold t s/5 := by
  have hs := hh.ne'
  rw [parity_readout _ _ _ hh,parity_readout _ _ _ hh]
  have ang : angular (blend l (shape s)) (shape t) h -
      angular (blend l (shape t)) (shape s) h =
      (1-l)*(shape t-shape s)*((-2)*h.square^2+4*crossed h+16*paired h) := by
    unfold angular blend fourthSum paired crossed Four.square
    ring
  have val : 2/3 - 2/15*angular (blend l (shape s)) (shape t) h / h.square^2 -
      (2/3 - 2/15*angular (blend l (shape t)) (shape s) h / h.square^2) =
      -(2/15)*((1-l)*(shape t-shape s))*((-2)*h.square^2+4*crossed h+16*paired h)/h.square^2 := by
    calc
      _ = -(2/15)*(angular (blend l (shape s)) (shape t) h -
          angular (blend l (shape t)) (shape s) h)/h.square^2 := by ring
      _ = _ := by rw [ang]; ring
  rw [val]
  simp only [abs_div,abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr hl),
    abs_of_nonneg (sq_nonneg h.square)]
  norm_num
  apply (div_le_iff₀ (sq_pos_of_pos hh)).mpr
  have hb := mul_le_mul_of_nonneg_left (angular_envelope h)
    (by positivity : 0 ≤ 2/15*((1-l)*|shape t-shape s|))
  simp only [neg_mul] at hb
  unfold threshold
  linarith

private theorem upper_bound (t s d e : ℝ) (hd : 0 ≤ d)
    (he : max (threshold t s-d) 0/5 ≤ e) : Feasible t s d e := by
  have construct (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) (budget : l*threshold t s ≤ d)
      (peak : (1-l)*threshold t s/5 ≤ e) : Feasible t s d e := by
    have br (x : ℝ) := blend_range l (shape x) lo hi (shape_range x).1 (shape_range x).2
    refine ⟨_,_,parity_probability _ (br s).1 (br s).2,
      parity_probability _ (br t).1 (br t).2,?_,?_⟩
    · rwa [blend_drift _ _ _ lo]
    · exact fun h hh => (blend_readout t s l h hh hi).trans peak
  by_cases enough : threshold t s ≤ d
  · apply construct 1 (by norm_num) (by norm_num) (by simpa using enough)
    rw [max_eq_right (sub_nonpos.mpr enough)] at he
    simpa using he
  · have htd : d < threshold t s := lt_of_not_ge enough
    have ht := hd.trans_lt htd
    have eq := div_mul_cancel₀ d ht.ne'
    rw [max_eq_left (sub_nonneg.mpr htd.le)] at he
    apply construct (d/threshold t s) (div_nonneg hd ht.le)
      ((div_le_one ht).mpr htd.le) eq.le
    linarith [show (1-d/threshold t s)*threshold t s=threshold t s-d by rw [sub_mul,one_mul,eq]]

/-- The two axial slope parameters and allowed change of the address distribution. -/
structure Calibration where
  first : ℝ
  second : ℝ
  budget : ℝ

def minimumError (C : Calibration) : ℝ :=
  max (threshold C.first C.second-C.budget) 0/5

def DistanceLaw (C : Calibration) (z : ℝ) : Prop :=
  ∀ e : ℝ, Feasible C.first C.second C.budget e ↔ 0 ≤ C.budget ∧ z ≤ e

/-- Exact feasible angular tolerances over all calibrated address distributions. -/
theorem axial_address_minimax (C : Calibration) : DistanceLaw C (minimumError C) := by
  intro e
  constructor
  · intro feas
    have bound := lower_bound _ _ _ _ feas
    obtain ⟨P,Q,_,_,hd,_⟩ := feas
    refine ⟨le_trans ?_ hd, bound⟩
    unfold drift
    positivity
  · rintro ⟨hd,he⟩
    exact upper_bound _ _ _ _ hd he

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

private theorem jointContrast (t s e : ℝ) (P Q : Address → ℝ)
    (hP : Probability P) (hQ : Probability Q)
    (h0 : ∀ h : Four, 0 < h.square → |readout P 0 h - readout Q 0 h| ≤ e)
    (h1 : ∀ h : Four, 0 < h.square → |readout P t h - readout Q s h| ≤ e) :
    2*threshold t s/15 ≤ e := by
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

/-- Common lower bound and a continuum of simultaneously attainable identity and terminal
errors for a pair of probability tables. The argument z is the endpoint matching drift. -/
def ExposureBounds (t s z : ℝ) : Prop :=
  (∀ (P Q : Address → ℝ) (e : ℝ), Probability P → Probability Q →
    (∀ h : Four, 0 < h.square → |readout P 0 h - readout Q 0 h| ≤ e) →
    (∀ h : Four, 0 < h.square → |readout P t h - readout Q s h| ≤ e) →
    2*z/15 ≤ e) ∧
  ∀ l : ℝ, 0 ≤ l → l ≤ 1 → ∃ P Q : Address → ℝ,
    Probability P ∧ Probability Q ∧ drift P Q = l*z ∧
    (∀ h : Four, 0 < h.square → |readout P 0 h - readout Q 0 h| ≤ 2/5*(l*z)) ∧
    ∀ h : Four, 0 < h.square → |readout P t h - readout Q s h| ≤ (1-l)*z/5

/-- A uniform error for both exposures bounds the endpoint mismatch from below. Parity-uniform
tables interpolate continuously from full mixing to exact terminal matching. -/
theorem two_exposure_bounds (t s : ℝ) : ExposureBounds t s (threshold t s) := by
  refine ⟨fun P Q e p q h0 h1 => jointContrast t s e P Q p q h0 h1, ?_⟩
  intro l lo hi
  have good (x : ℝ) := blend_range l (shape x) lo hi (shape_range x).1 (shape_range x).2
  refine ⟨_,_,parity_probability _ (good s).1 (good s).2,
    parity_probability _ (good t).1 (good t).2,blend_drift t s l lo,?_,?_⟩
  · intro h hh
    have b := startTable (blend l (shape s)) (blend l (shape t)) h hh
    rwa [← parity_drift (blend l (shape s)) (blend l (shape t)),blend_drift _ _ _ lo] at b
  · exact fun h hh => blend_readout t s l h hh hi

end D5.S3.Geometry.AngularReadouts.AxialAddressMinimax
