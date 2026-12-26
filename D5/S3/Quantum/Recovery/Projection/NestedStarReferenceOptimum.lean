/- GID: D5/S3/Quantum/Recovery/Projection/NestedStarReferenceOptimum
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/NestedStarReferenceOptimum
   mirror-E: none(waiver:nested-star-reference-cone-and-optimum)
   anchors: []
   utility: none
   digest: Exact scalar cone equivalence and analytic two-route optimum for arbitrary reference dimension. -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace NestedStarReferenceOptimum
noncomputable section

/-- An exact one-dimensional copositivity criterion, including zero
leading and constant coefficients. -/
theorem quadratic_test (A B C : ℝ) (hA : 0≤A) (hC : 0≤C) :
    (∀ z : ℝ,0≤z → 0≤A*z^2+B*z+C) ↔ -2*Real.sqrt (A*C)≤B := by
  constructor
  · intro h
    by_contra! hb
    have hneg : B<0 := by linarith [Real.sqrt_nonneg (A*C)]
    by_cases ha : A=0
    · let z := (C+1)/(-B)
      have hz : 0≤z := div_nonneg (by linarith) (by linarith)
      have hh := h z hz
      have he : A*z^2+B*z+C = -1 := by
        rw [ha,zero_mul,zero_add]
        dsimp [z]
        field_simp [hneg.ne]
        ring
      rw [he] at hh
      norm_num at hh
    · have hApos : 0<A := lt_of_le_of_ne hA (Ne.symm ha)
      let z := -B/(2*A)
      have hz : 0≤z := div_nonneg (by linarith) (by positivity)
      have hh := mul_nonneg (show 0≤4*A by positivity) (h z hz)
      have he : 4*A*(A*z^2+B*z+C)=4*A*C-B^2 := by
        dsimp [z]
        field_simp [ha]
        ring
      rw [he] at hh
      have hs := Real.sq_sqrt (mul_nonneg hA hC)
      have hm := mul_pos (show 0< -B-2*Real.sqrt (A*C) by linarith)
        (show 0< -B+2*Real.sqrt (A*C) by linarith [Real.sqrt_nonneg (A*C)])
      nlinarith
  · intro h z hz
    rw [Real.sqrt_mul hA] at h
    have hm := mul_nonneg (show 0≤B+2*Real.sqrt A*Real.sqrt C by linarith) hz
    have he : A*z^2+B*z+C =
        (Real.sqrt A*z-Real.sqrt C)^2+(B+2*Real.sqrt A*Real.sqrt C)*z := by
      calc
        _ = (Real.sqrt A)^2*z^2+B*z+(Real.sqrt C)^2 := by rw [Real.sq_sqrt hA,Real.sq_sqrt hC]
        _ = _ := by ring
    rw [he]
    exact add_nonneg (sq_nonneg _) hm

def residual (x0 x1 y0 y1 p : ℝ) : ℝ :=
  (x0*(1-p)+x1*p)*(y0*(1-p)+y1*p)-p*(1-p)

/-- The exact change of chart p=z/(1+z) turns the uniform-state PSD
determinant into a quadratic on the nonnegative half-line. -/
theorem residual_chart (x0 x1 y0 y1 z : ℝ) (hz : 0≤z) :
    (1+z)^2*residual x0 x1 y0 y1 (z/(1+z)) =
      x1*y1*z^2+(x0*y1+x1*y0-1)*z+x0*y0 := by
  unfold residual
  field_simp [show 1+z≠0 by linarith]
  ring

theorem sqrt_sum_criterion (X Y : ℝ) (hX : 0≤X) (hY : 0≤Y) :
    -2*Real.sqrt (X*Y)≤X+Y-1 ↔ 1≤Real.sqrt X+Real.sqrt Y := by
  rw [Real.sqrt_mul hX]
  have hx:=Real.sq_sqrt hX
  have hy:=Real.sq_sqrt hY
  have hxn:=Real.sqrt_nonneg X
  have hyn:=Real.sqrt_nonneg Y
  constructor
  · intro h
    by_contra! hh
    have hp:=mul_pos (show 0<1-(Real.sqrt X+Real.sqrt Y) by linarith)
      (show 0<1+(Real.sqrt X+Real.sqrt Y) by linarith)
    nlinarith
  · intro h
    have hp:=mul_nonneg (show 0≤Real.sqrt X+Real.sqrt Y-1 by linarith)
      (show 0≤Real.sqrt X+Real.sqrt Y+1 by positivity)
    nlinarith

/-- The uniform-other-coordinate determinant condition on the whole unit
interval is exactly a sum of two geometric means. -/
theorem residual_iff_sqrt
    (x0 x1 y0 y1 : ℝ) (hx0 : 0≤x0) (hx1 : 0≤x1)
    (hy0 : 0≤y0) (hy1 : 0≤y1) :
    (∀ p : ℝ,0≤p → p≤1 → 0≤residual x0 x1 y0 y1 p) ↔
      1≤Real.sqrt (x0*y1)+Real.sqrt (x1*y0) := by
  let A:=x1*y1
  let B:=x0*y1+x1*y0-1
  let C:=x0*y0
  have hA : 0≤A := mul_nonneg hx1 hy1
  have hC : 0≤C := mul_nonneg hx0 hy0
  have he : A*C=(x0*y1)*(x1*y0) := by unfold A C; ring
  have hmid : (∀ z : ℝ,0≤z → 0≤A*z^2+B*z+C) ↔
      1≤Real.sqrt (x0*y1)+Real.sqrt (x1*y0) := by
    rw [quadratic_test A B C hA hC,he]
    exact sqrt_sum_criterion _ _ (mul_nonneg hx0 hy1) (mul_nonneg hx1 hy0)
  rw [←hmid]
  constructor
  · intro h z hz
    let p:=z/(1+z)
    have hp : 0≤p := div_nonneg hz (by linarith)
    have hp' : p≤1 := (div_le_one (by linarith : 0<1+z)).2 (by linarith)
    have hs:=mul_nonneg (sq_nonneg (1+z)) (h p hp hp')
    change 0≤(1+z)^2*residual x0 x1 y0 y1 (z/(1+z)) at hs
    rw [residual_chart x0 x1 y0 y1 z hz] at hs
    exact hs
  · intro h p hp hp'
    by_cases hp1 : p=1
    · rw [hp1]
      simpa [residual] using hA
    · have hu : 0<1-p := by
        exact sub_pos.mpr (lt_of_le_of_ne hp' hp1)
      let z:=p/(1-p)
      have hz : 0≤z := div_nonneg hp hu.le
      have hs:=mul_nonneg (sq_nonneg (1-p)) (h z hz)
      have he' : (1-p)^2*(A*z^2+B*z+C)=residual x0 x1 y0 y1 p := by
        unfold A B C z residual
        field_simp [hu.ne']
        ring
      rwa [he'] at hs

/-- Exact finite rotated-cone representation of the determinant test.
The real variables u,v are the two geometric-mean epigraph witnesses. -/
theorem residual_iff_cone
    (x0 x1 y0 y1 : ℝ) (hx0 : 0≤x0) (hx1 : 0≤x1)
    (hy0 : 0≤y0) (hy1 : 0≤y1) :
    (∀ p : ℝ,0≤p → p≤1 → 0≤residual x0 x1 y0 y1 p) ↔
      ∃ u v : ℝ,0≤u ∧ 0≤v ∧ u^2≤x0*y1 ∧ v^2≤x1*y0 ∧ 1≤u+v := by
  rw [residual_iff_sqrt x0 x1 y0 y1 hx0 hx1 hy0 hy1]
  constructor
  · intro h
    exact ⟨Real.sqrt (x0*y1),Real.sqrt (x1*y0),Real.sqrt_nonneg _,Real.sqrt_nonneg _,
      (Real.sq_sqrt (mul_nonneg hx0 hy1)).le,(Real.sq_sqrt (mul_nonneg hx1 hy0)).le,h⟩
  · rintro ⟨u,v,hu,hv,hu',hv',hs⟩
    exact hs.trans (add_le_add (Real.le_sqrt_of_sq_le hu') (Real.le_sqrt_of_sq_le hv'))

def routeA (t h d k p : ℝ) : ℝ := t+h*p+d*(1-p)/k
def routeB (t α d k l p : ℝ) : ℝ := t+(1-d)*(1-p)/l+α*p/(k*l)

/-- Exact endpoint residual identities for the actual symmetric routing
parameters. These are the four nonnegative affine factors of the SOCP. -/
theorem route_residual (t h α d k l p : ℝ) (hk : k≠0) (hl : l≠0) :
    routeA t h d k p*routeB t α d k l p-p*routeB t α d k l p-
      (1-p)*routeA t h d k p =
      residual (t+d/k) (t+h-1) (t+(1-d)/l-1) (t+α/(k*l)) p := by
  unfold residual routeA routeB
  field_simp [hk,hl]
  ring

/-- The exact resolvent condition is equivalent to the determinant test
once the two physical denominators are positive. -/
theorem resolvent_iff_determinant (A B p : ℝ) (hA : 0<A) (hB : 0<B) :
    p/A+(1-p)/B≤1 ↔ 0≤A*B-p*B-(1-p)*A := by
  have hh : (p/A+(1-p)/B)*(A*B)=p*B+(1-p)*A := by
    field_simp [hA.ne',hB.ne']
  constructor
  · intro h
    have h' := mul_le_mul_of_nonneg_right h (mul_nonneg hA.le hB.le)
    rw [hh,one_mul] at h'
    linarith
  · intro h
    have h' : (p/A+(1-p)/B)*(A*B)≤1*(A*B) := by rw [hh,one_mul]; linarith
    exact (mul_le_mul_iff_of_pos_right (mul_pos hA hB)).mp h'


def objective (t D E k x y : ℝ) : ℝ :=
  Real.sqrt ((t+D-x)*(t+E-y))+k*Real.sqrt (x*y)

/-- Two-vector Cauchy in exactly the form needed for the two-route
objective, proved by the squared orthogonal minor. -/
theorem two_root_cauchy (a b x y k : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hx : 0≤x) (hy : 0≤y) (_hk : 0≤k) :
    Real.sqrt (a*b)+k*Real.sqrt (x*y) ≤
      Real.sqrt ((a+x)*(b+k^2*y)) := by
  have he : (Real.sqrt a*Real.sqrt b+k*Real.sqrt x*Real.sqrt y)^2+
      (k*Real.sqrt a*Real.sqrt y-Real.sqrt x*Real.sqrt b)^2 =
      ((Real.sqrt a)^2+(Real.sqrt x)^2)*((Real.sqrt b)^2+k^2*(Real.sqrt y)^2) := by ring
  rw [Real.sq_sqrt ha,Real.sq_sqrt hx,Real.sq_sqrt hb,Real.sq_sqrt hy] at he
  rw [Real.sqrt_mul ha,Real.sqrt_mul hx]
  apply Real.le_sqrt_of_sq_le
  nlinarith only [he,sq_nonneg (k*Real.sqrt a*Real.sqrt y-Real.sqrt x*Real.sqrt b)]

theorem objective_cauchy (t D E k x y : ℝ)
    (ht : 0<t) (hD : 0≤D) (_hE : 0≤E) (hk : 1≤k)
    (hx : 0≤x) (hx' : x≤D) (hy : 0≤y) (hy' : y≤E) :
    objective t D E k x y≤Real.sqrt ((t+D)*(t+k^2*E)) := by
  have ha : 0≤t+D-x := by linarith
  have hb : 0≤t+E-y := by linarith
  have hk0 : 0≤k := by linarith
  have h := two_root_cauchy _ _ _ _ _ ha hb hx hy hk0
  unfold objective
  apply le_trans h
  apply Real.sqrt_le_sqrt
  have hm := mul_nonneg (show 0≤k^2-1 by nlinarith [mul_nonneg hk0 (show 0≤k-1 by linarith)]) (sub_nonneg.mpr hy')
  have hc : t+E-y+k^2*y≤t+k^2*E := by nlinarith
  have hh:=mul_le_mul_of_nonneg_left hc (show 0≤t+D by linarith)
  nlinarith

/-- Algebraic corner certificate for the clipped regime, with no derivative
or compactness argument. Both coefficients are checked by squared inequalities. -/
theorem objective_corner (t D E k x y : ℝ)
    (ht : 0<t) (hE : 0<E) (hDE : E≤D) (hk : 1≤k) (hclip : D≤k^2*E)
    (hx : 0≤x) (hx' : x≤D) (hy : 0≤y) (hy' : y≤E) :
    objective t D E k x y≤t+k*Real.sqrt (D*E) := by
  have hD : 0<D := lt_of_lt_of_le hE hDE
  have hk0 : 0≤k := by linarith
  have hks : 1≤k^2 := by nlinarith [mul_nonneg hk0 (show 0≤k-1 by linarith)]
  have hde : 0<D*E := mul_pos hD hE
  have hxy : 0≤x*y := mul_nonneg hx hy
  let z := Real.sqrt (D*E)
  let r := Real.sqrt (x*y)
  have hz : 0<z := Real.sqrt_pos.2 hde
  have hr : 0≤r := Real.sqrt_nonneg _
  have hz2 : z^2=D*E := Real.sq_sqrt hde.le
  have h1 : z≤k*E := by
    apply (Real.sqrt_le_iff).2
    refine ⟨mul_nonneg hk0 hE.le,?_⟩
    have hh:=mul_le_mul_of_nonneg_right hclip hE.le
    nlinarith
  have h2 : z≤k*D := by
    apply (Real.sqrt_le_iff).2
    refine ⟨mul_nonneg hk0 hD.le,?_⟩
    have hh:=mul_le_mul_of_nonneg_left hDE hD.le
    have hh' := mul_le_mul_of_nonneg_right hks (sq_nonneg D)
    nlinarith
  have hamgm : Real.sqrt ((t+D-x)*(t+E-y))≤t+((D-x)+(E-y))/2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by linarith,?_⟩
    nlinarith [sq_nonneg ((D-x)-(E-y))]
  have hweighted : 2*z*r≤E*x+D*y := by
    change 2*Real.sqrt (D*E)*Real.sqrt (x*y)≤E*x+D*y
    have hsq := sq_nonneg (Real.sqrt E*Real.sqrt x-Real.sqrt D*Real.sqrt y)
    rw [Real.sqrt_mul hD.le,Real.sqrt_mul hx]
    have he' : (Real.sqrt E*Real.sqrt x-Real.sqrt D*Real.sqrt y)^2 =
        (Real.sqrt E)^2*(Real.sqrt x)^2+(Real.sqrt D)^2*(Real.sqrt y)^2-
          2*Real.sqrt E*Real.sqrt x*Real.sqrt D*Real.sqrt y := by ring
    rw [he',Real.sq_sqrt hE.le,Real.sq_sqrt hx,Real.sq_sqrt hD.le,Real.sq_sqrt hy] at hsq
    nlinarith only [hsq]
  have hgap : E*(D-x)+D*(E-y)≤2*z*(z-r) := by nlinarith only [hz2,hweighted]
  have hmul1:=mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hx')
  have hmul2:=mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hy')
  have hmul3:=mul_le_mul_of_nonneg_left hgap hk0
  have hh : 0≤2*z*(k*(z-r)-((D-x)+(E-y))/2) := by nlinarith only [hmul1,hmul2,hmul3]
  have hbound : ((D-x)+(E-y))/2≤k*(z-r) := by
    by_contra! h
    have hneg := mul_neg_of_pos_of_neg (show 0<2*z by positivity)
      (show k*(z-r)-((D-x)+(E-y))/2<0 by linarith)
    linarith
  unfold objective
  change Real.sqrt ((t+D-x)*(t+E-y))+k*r≤t+k*z
  linarith

theorem objective_corner_attain (t D E k : ℝ) (ht : 0<t) :
    objective t D E k D E=t+k*Real.sqrt (D*E) := by
  unfold objective
  rw [show t+D-D=t by ring,show t+E-E=t by ring,Real.sqrt_mul_self ht.le]

def pivotX (t D E k : ℝ) : ℝ := (t+D)*k^2*E/(t+k^2*E)

/-- Exact equality in the Cauchy branch at the explicit feasible point
(x,y)=(pivotX,E). -/
theorem objective_cauchy_attain (t D E k : ℝ)
    (ht : 0<t) (hD : 0≤D) (hE : 0≤E) (hk : 1≤k) (hopen : k^2*E≤D) :
    0≤pivotX t D E k ∧ pivotX t D E k≤D ∧
      objective t D E k (pivotX t D E k) E=Real.sqrt ((t+D)*(t+k^2*E)) := by
  let x:=pivotX t D E k
  let T:=t+D
  let V:=t+k^2*E
  have hT : 0<T := by dsimp [T]; linarith
  have hV : 0<V := by dsimp [V]; positivity
  have hx : 0≤x := by unfold x pivotX; positivity
  have hx' : x≤D := by
    change T*k^2*E/V≤D
    rw [div_le_iff₀ hV]
    unfold T V
    have hh:=mul_le_mul_of_nonneg_left hopen ht.le
    nlinarith
  have hxV : x*V=T*k^2*E := (div_mul_cancel₀ _ hV.ne')
  have ha : 0≤T-x := by dsimp [T]; linarith
  have haV : (T-x)*V=T*t := by dsimp [V] at *; nlinarith
  have hr1 : Real.sqrt ((T-x)*t)=t*Real.sqrt (T/V) := by
    have hh : T-x=T*t/V := (eq_div_iff hV.ne').2 haV
    rw [hh,show T*t/V*t=t^2*(T/V) by ring,Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht.le]
  have hr2 : Real.sqrt (x*E)=k*E*Real.sqrt (T/V) := by
    have hh : x=T*k^2*E/V := rfl
    rw [hh,show T*k^2*E/V*E=(k*E)^2*(T/V) by ring,Real.sqrt_mul (sq_nonneg (k*E)),Real.sqrt_sq (mul_nonneg (by linarith) hE)]
  have hr3 : V*Real.sqrt (T/V)=Real.sqrt (T*V) := by
    have hsq:=Real.sq_sqrt (div_nonneg hT.le hV.le)
    have hsq' := Real.sq_sqrt (mul_nonneg hT.le hV.le)
    have he : (V*Real.sqrt (T/V))^2=T*V := by
      rw [mul_pow,hsq]
      field_simp [hV.ne']
    apply le_antisymm
    · apply Real.le_sqrt_of_sq_le
      exact he.le
    · exact (Real.sqrt_le_iff).2 ⟨mul_nonneg hV.le (Real.sqrt_nonneg _),by rw [he]⟩
  refine ⟨hx,hx',?_⟩
  change Real.sqrt ((T-x)*(t+E-E))+k*Real.sqrt (x*E)=Real.sqrt (T*V)
  rw [show t+E-E=t by ring,hr1,hr2]
  calc
    _ = V*Real.sqrt (T/V) := by dsimp [V]; ring
    _ = _ := hr3

/-- A single piecewise maximum certifies elimination of the extra
hub-to-nonhub route: a maximizer always uses y=E. -/
theorem objective_exact_maximum (t D E k : ℝ)
    (ht : 0<t) (hD : 0≤D) (hE : 0≤E) (hDE : E≤D) (hk : 1≤k) :
    let M:=if k^2*E≤D then Real.sqrt ((t+D)*(t+k^2*E)) else t+k*Real.sqrt (D*E)
    (∀ x y : ℝ,0≤x → x≤D → 0≤y → y≤E → objective t D E k x y≤M) ∧
    ∃ x,0≤x ∧ x≤D ∧ objective t D E k x E=M := by
  dsimp only
  by_cases h : k^2*E≤D
  · rw [ite_eq_left h]
    exact ⟨fun x y hx hx' hy hy' => objective_cauchy t D E k x y ht hD hE hk hx hx' hy hy',
      ⟨pivotX t D E k,objective_cauchy_attain t D E k ht hD hE hk h⟩⟩
  · rw [ite_eq_right h]
    have hEpos : 0<E := by
      by_contra! h'
      have hz : E=0 := le_antisymm h' hE
      rw [hz,mul_zero] at h
      exact h hD
    exact ⟨fun x y hx hx' hy hy' => objective_corner t D E k x y ht hEpos hDE hk (le_of_not_ge h) hx hx' hy hy',
      ⟨D,hD,le_rfl,objective_corner_attain t D E k ht⟩⟩


def routeObjective (t a b k l α d : ℝ) : ℝ :=
  Real.sqrt ((t+d/k)*(t+α/(k*l)))+Real.sqrt ((a-α)*(b-d)/l)

/-- The original routing rectangle is exactly the Cauchy/AMGM rectangle. -/
theorem route_objective_transform (t a b k l α d : ℝ)
    (hk : 0<k) (hl : 0<l) (_ha : 0≤a) (_hb : 0≤b)
    (_hα : 0≤α) (_hα' : α≤a) (_hd : 0≤d) (_hd' : d≤b) :
    routeObjective t a b k l α d =
      objective t (b/k) (a/(k*l)) k (b/k-d/k) (a/(k*l)-α/(k*l)) := by
  unfold routeObjective objective
  rw [show t+b/k-(b/k-d/k)=t+d/k by ring,
    show t+a/(k*l)-(a/(k*l)-α/(k*l))=t+α/(k*l) by ring]
  have he : (a-α)*(b-d)/l =
      k^2*((b/k-d/k)*(a/(k*l)-α/(k*l))) := by
    field_simp [hk.ne',hl.ne']
  rw [he,Real.sqrt_mul (sq_nonneg k),Real.sqrt_sq hk.le]

/-- The optimum over the original routing rectangle is attained with no
cross-routing from hub to nonhub labels (α=0). -/
theorem routeObjective_exact_max (t a b k l : ℝ)
    (ht : 0<t) (ha : 0≤a) (hb : 0≤b) (hk : 1≤k) (hl : 0<l) (hab : a≤l*b) :
    let C:=k*a/l
    let D:=b/k
    let M:=if C≤D then Real.sqrt ((t+C)*(t+D)) else t+Real.sqrt (a*b/l)
    (∀ α d : ℝ,0≤α → α≤a → 0≤d → d≤b → routeObjective t a b k l α d≤M) ∧
    ∃ d,0≤d ∧ d≤b ∧ routeObjective t a b k l 0 d=M := by
  let D:=b/k
  let E:=a/(k*l)
  let C:=k*a/l
  have hkpos : 0<k := by linarith
  have hkℓ : 0<k*l := mul_pos hkpos hl
  have hD : 0≤D := div_nonneg hb hkpos.le
  have hE : 0≤E := div_nonneg ha hkℓ.le
  have hDE : E≤D := by
    change a/(k*l)≤b/k
    rw [div_le_iff₀ hkℓ]
    have hh : b/k*(k*l)=l*b := by field_simp [hkpos.ne']
    rwa [hh]
  have hC : k^2*E=C := by
    unfold E C
    field_simp [hkpos.ne',hl.ne']
  have hgeom : k*Real.sqrt (D*E)=Real.sqrt (a*b/l) := by
    calc
      _ = Real.sqrt (k^2)*Real.sqrt (D*E) := by rw [Real.sqrt_sq hkpos.le]
      _ = Real.sqrt (k^2*(D*E)) := (Real.sqrt_mul (sq_nonneg k) _).symm
      _ = _ := by
        congr 1
        unfold D E
        field_simp [hkpos.ne',hl.ne']
  have H := objective_exact_maximum t D E k ht hD hE hDE hk
  dsimp only at H
  rw [hC,mul_comm (t+D),hgeom] at H
  change (∀ α d : ℝ,0≤α → α≤a → 0≤d → d≤b →
      routeObjective t a b k l α d≤(if C≤D then Real.sqrt ((t+C)*(t+D)) else t+Real.sqrt (a*b/l))) ∧
    ∃ d,0≤d ∧ d≤b ∧ routeObjective t a b k l 0 d=
      (if C≤D then Real.sqrt ((t+C)*(t+D)) else t+Real.sqrt (a*b/l))
  constructor
  · intro α d hα hα' hd hd'
    let x:=D-d/k
    let y:=E-α/(k*l)
    have hx : 0≤x := sub_nonneg.mpr (div_le_div_of_nonneg_right hd' hkpos.le)
    have hx' : x≤D := sub_le_self _ (div_nonneg hd hkpos.le)
    have hy : 0≤y := sub_nonneg.mpr (div_le_div_of_nonneg_right hα' hkℓ.le)
    have hy' : y≤E := sub_le_self _ (div_nonneg hα hkℓ.le)
    rw [route_objective_transform t a b k l α d hkpos hl ha hb hα hα' hd hd']
    exact H.1 x y hx hx' hy hy'
  · obtain ⟨x,hx,hx',hh⟩ := H.2
    let d:=k*(D-x)
    have hd : 0≤d := mul_nonneg hkpos.le (sub_nonneg.mpr hx')
    have hD' : 0≤D-x := sub_nonneg.mpr hx'
    have hd' : d≤b := by
      have hh' := mul_le_mul_of_nonneg_left (sub_le_self D hx) hkpos.le
      have he : k*D=b := by unfold D; field_simp [hkpos.ne']
      rw [he] at hh'
      exact hh'
    refine ⟨d,hd,hd',?_⟩
    rw [route_objective_transform t a b k l 0 d hkpos hl ha hb (by norm_num) ha hd hd']
    have hx'': b/k-d/k=x := by unfold d D; field_simp [hkpos.ne']; ring
    have hy'': a/(k*l)-0/(k*l)=E := by unfold E; ring
    rw [hx'',hy'']
    exact hh

def countFloor (R m : ℝ) : ℝ := max (m/(m+1)) ((R-1)/R)
def aWeight (m t : ℝ) : ℝ := 1-(m+1)*(1-t)
def bWeight (l t : ℝ) : ℝ := 1-l*(1-t)
def cWeight (m k l t : ℝ) : ℝ := k*aWeight m t/l
def dWeight (l k t : ℝ) : ℝ := bWeight l t/k
def rootProduct (m l k t : ℝ) : ℝ := (t+cWeight m k l t)*(t+dWeight l k t)
def baseObjective (m l t : ℝ) : ℝ := t+Real.sqrt (aWeight m t*bWeight l t/l)
def scalarOptimum (m l k t : ℝ) : ℝ :=
  if cWeight m k l t≤dWeight l k t then Real.sqrt (rootProduct m l k t) else baseObjective m l t

/-- The uniform-coordinate fidelity lower bound and counting lower bound
imply the rectangle parameters, including the comparison D≥E. -/
theorem countFloor_parameters (R m t : ℝ)
    (hR : 2≤R) (hm : 0<m) (ht : countFloor R m≤t) (ht' : t<1) :
    let l:=R-1
    0<t ∧ 0≤aWeight m t ∧ 0<bWeight l t ∧ aWeight m t<l*bWeight l t := by
  let l:=R-1
  have hRpos : 0<R := by linarith
  have hl : 1≤l := by dsimp [l]; linarith
  have hm1 : 0<m+1 := by linarith
  have hf1 : m/(m+1)≤t := (le_max_left _ _).trans ht
  have hf2 : (R-1)/R≤t := (le_max_right _ _).trans ht
  have ha := (div_le_iff₀ hm1).1 hf1
  have hb := (div_le_iff₀ hRpos).1 hf2
  have hq : 0<1-t := by linarith
  have hqR : 0≤1-R*(1-t) := by nlinarith
  have hlq : 0≤l-1 := by linarith
  have hm_q := mul_pos hm hq
  have hprod := mul_nonneg hlq hqR
  change 0<t ∧ 0≤aWeight m t ∧ 0<bWeight l t ∧ aWeight m t<l*bWeight l t
  have htt : 0<t := lt_of_lt_of_le (div_pos hm hm1) hf1
  refine ⟨htt,?_,?_,?_⟩
  · unfold aWeight
    nlinarith
  · unfold bWeight l
    nlinarith
  · unfold aWeight bWeight l at *
    nlinarith


end
end NestedStarReferenceOptimum
#print axioms NestedStarReferenceOptimum.quadratic_test
#print axioms NestedStarReferenceOptimum.residual_chart
#print axioms NestedStarReferenceOptimum.sqrt_sum_criterion
#print axioms NestedStarReferenceOptimum.residual_iff_sqrt
#print axioms NestedStarReferenceOptimum.residual_iff_cone
#print axioms NestedStarReferenceOptimum.route_residual
#print axioms NestedStarReferenceOptimum.resolvent_iff_determinant
#print axioms NestedStarReferenceOptimum.two_root_cauchy
#print axioms NestedStarReferenceOptimum.objective_cauchy
#print axioms NestedStarReferenceOptimum.objective_corner
#print axioms NestedStarReferenceOptimum.objective_corner_attain
#print axioms NestedStarReferenceOptimum.objective_cauchy_attain
#print axioms NestedStarReferenceOptimum.objective_exact_maximum
#print axioms NestedStarReferenceOptimum.route_objective_transform
#print axioms NestedStarReferenceOptimum.routeObjective_exact_max
#print axioms NestedStarReferenceOptimum.countFloor_parameters
