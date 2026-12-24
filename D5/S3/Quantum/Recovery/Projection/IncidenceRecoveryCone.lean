/- GID: D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone
   mirror-E: none(waiver:incidence-recovery-cone)
   anchors: []
   utility: none
   digest: Exact size-two incidence row cone and probability-to-quartic tests. -/
import D5.S3.Quantum.Recovery.Projection.NestedStarReferenceOptimum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
namespace IncidenceRecoveryCone
noncomputable section
open NestedStarReferenceOptimum

def rowA (t a b p : ℝ) : ℝ := t+a*p+b*(1-p)
def rowD (t c d p : ℝ) : ℝ := t+c*p+d*(1-p)

theorem row_affine_residual (t a b c d p : ℝ) :
    rowA t a b p-p=(t+b)*(1-p)+(t+a-1)*p ∧
    rowD t c d p-(1-p)=(t+d-1)*(1-p)+(t+c)*p := by
  unfold rowA rowD
  constructor <;> ring

theorem row_determinant (t a b c d p : ℝ) :
    rowA t a b p*rowD t c d p-p*rowD t c d p-(1-p)*rowA t a b p =
      NestedStarReferenceOptimum.residual (t+b) (t+a-1) (t+d-1) (t+c) p := by
  unfold rowA rowD NestedStarReferenceOptimum.residual
  ring

def rowCone (t a b c d : ℝ) : Prop :=
  0≤t+b ∧ 0≤t+a-1 ∧ 0≤t+d-1 ∧ 0≤t+c ∧
  ∃ u v : ℝ, 0≤u ∧ 0≤v ∧ u^2≤(t+b)*(t+c) ∧
    v^2≤(t+a-1)*(t+d-1) ∧ 1≤u+v

/-- Exact closed row cone, including t=0, equivalent to all scalar
principal minors of the two-coordinate rank-one residual. -/
theorem row_cone_iff_minors (t a b c d : ℝ)
    (ht : 0≤t) (hb : 0≤b) (hc : 0≤c) :
    rowCone t a b c d ↔
    ∀ p : ℝ, 0≤p → p≤1 →
      0≤rowA t a b p-p ∧ 0≤rowD t c d p-(1-p) ∧
      0≤rowA t a b p*rowD t c d p-p*rowD t c d p-(1-p)*rowA t a b p := by
  constructor
  · rintro ⟨hx0,hx1,hy0,hy1,hcone⟩ p hp hp1
    have hdet := (residual_iff_cone (t+b) (t+a-1) (t+d-1) (t+c) hx0 hx1 hy0 hy1).2 hcone p hp hp1
    have h := row_affine_residual t a b c d p
    rw [h.1,h.2,row_determinant]
    exact ⟨add_nonneg (mul_nonneg hx0 (sub_nonneg.mpr hp1)) (mul_nonneg hx1 hp),
      add_nonneg (mul_nonneg hy0 (sub_nonneg.mpr hp1)) (mul_nonneg hy1 hp),hdet⟩
  · intro H
    have hx1 : 0≤t+a-1 := by simpa [rowA] using (H 1 (by norm_num) (by norm_num)).1
    have hy0 : 0≤t+d-1 := by simpa [rowD] using (H 0 (by norm_num) (by norm_num)).2.1
    have hx0 : 0≤t+b := add_nonneg ht hb
    have hy1 : 0≤t+c := add_nonneg ht hc
    refine ⟨hx0,hx1,hy0,hy1,?_⟩
    apply (residual_iff_cone (t+b) (t+a-1) (t+d-1) (t+c) hx0 hx1 hy0 hy1).1
    intro p hp hp1
    rw [←row_determinant]
    exact (H p hp hp1).2.2

theorem row_cone_iff_resolvent (t a b c d : ℝ)
    (ht : 0<t) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    rowCone t a b c d ↔ ∀ p : ℝ,0≤p → p≤1 →
      p/rowA t a b p+(1-p)/rowD t c d p≤1 := by
  have hA (p : ℝ) (hp : 0≤p) (hp1 : p≤1) : 0<rowA t a b p := by
    unfold rowA
    positivity [sub_nonneg.mpr hp1]
  have hD (p : ℝ) (hp : 0≤p) (hp1 : p≤1) : 0<rowD t c d p := by
    unfold rowD
    positivity [sub_nonneg.mpr hp1]
  rw [row_cone_iff_minors t a b c d ht.le hb hc]
  constructor
  · intro H p hp hp1
    exact (resolvent_iff_determinant _ _ _ (hA p hp hp1) (hD p hp hp1)).2 (H p hp hp1).2.2
  · intro H p hp hp1
    have hh := H p hp hp1
    have hpa : 0≤p/rowA t a b p := div_nonneg hp (hA p hp hp1).le
    have hpd : 0≤(1-p)/rowD t c d p := div_nonneg (sub_nonneg.mpr hp1) (hD p hp hp1).le
    have h1 : p/rowA t a b p≤1 := by linarith
    have h2 : (1-p)/rowD t c d p≤1 := by linarith
    have h1' := (div_le_one (hA p hp hp1)).1 h1
    have h2' := (div_le_one (hD p hp hp1)).1 h2
    exact ⟨sub_nonneg.mpr h1',sub_nonneg.mpr h2',
      (resolvent_iff_determinant _ _ _ (hA p hp hp1) (hD p hp hp1)).1 hh⟩

variable {I : Type*} [Fintype I]
def prob (p : I → ℝ) : Prop := (∀ i,0≤p i) ∧ ∑ i,p i=1

def rowProbability (t : ℝ) (B : I → I → ℝ) (p q : I → ℝ) : Prop :=
  (∑ i,Real.sqrt (p i*q i))^2≤t+∑ l,∑ i,B l i*p i*q l

def rowQuartic (t : ℝ) (B : I → I → ℝ) (x y : I → ℝ) : ℝ :=
  t*(∑ i,(x i)^2)*(∑ i,(y i)^2)+(∑ l,∑ i,B l i*(x i)^2*(y l)^2)-
    (∑ i,x i*y i)^2

/-- The homogeneous quadratic-product test restricted to nonnegative
unit vectors is exactly the probability simplex row criterion. -/
theorem quartic_unit_iff_probability (t : ℝ) (B : I → I → ℝ) :
    (∀ x y : I → ℝ,(∀ i,0≤x i) → (∀ i,0≤y i) →
      (∑ i,(x i)^2)=1 → (∑ i,(y i)^2)=1 → 0≤rowQuartic t B x y) ↔
    (∀ p q : I → ℝ,prob p → prob q → rowProbability t B p q) := by
  constructor
  · intro H p q hp hq
    have h := H (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (q i))
      (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
      (by simp only [Real.sq_sqrt (hp.1 _)]; exact hp.2)
      (by simp only [Real.sq_sqrt (hq.1 _)]; exact hq.2)
    unfold rowQuartic at h
    have hx : (∑ i,(Real.sqrt (p i))^2)=1 := by simp only [Real.sq_sqrt (hp.1 _)]; exact hp.2
    have hy : (∑ i,(Real.sqrt (q i))^2)=1 := by simp only [Real.sq_sqrt (hq.1 _)]; exact hq.2
    rw [hx,hy,mul_one,mul_one] at h
    simp only [Real.sq_sqrt (hp.1 _), Real.sq_sqrt (hq.1 _), ←Real.sqrt_mul (hp.1 _)] at h
    exact sub_nonneg.mp h
  · intro H x y hx hy hxs hys
    have hp : prob (fun i => (x i)^2) := ⟨fun _ => sq_nonneg _,hxs⟩
    have hq : prob (fun i => (y i)^2) := ⟨fun _ => sq_nonneg _,hys⟩
    have h := H _ _ hp hq
    unfold rowProbability at h
    simp only [←mul_pow,Real.sqrt_sq (mul_nonneg (hx _) (hy _))] at h
    unfold rowQuartic
    rw [hxs,hys,mul_one,mul_one]
    exact sub_nonneg.mpr h
/-- Absolute coordinate magnitudes give the worst quartic residual
among all choices of real coordinate signs. -/
theorem quartic_abs_le (t : ℝ) (B : I → I → ℝ) (x y : I → ℝ) :
    rowQuartic t B (fun i => |x i|) (fun i => |y i|)≤rowQuartic t B x y := by
  have h := Finset.abs_sum_le_sum_abs (fun i => x i*y i) Finset.univ
  simp only [abs_mul] at h
  have h0 : 0≤∑ i,|x i| * |y i| := Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hs := mul_nonneg (sub_nonneg.mpr h) (add_nonneg h0 (abs_nonneg (∑ i,x i*y i)))
  have hsq : (∑ i,x i*y i)^2≤(∑ i,|x i| * |y i|)^2 := by nlinarith only [hs,sq_abs (∑ i,x i*y i)]
  unfold rowQuartic
  simp only [sq_abs]
  linarith

theorem quartic_scale (t : ℝ) (B : I → I → ℝ) (x y : I → ℝ) (r s : ℝ) :
    rowQuartic t B (fun i => r*x i) (fun i => s*y i)=r^2*s^2*rowQuartic t B x y := by
  have hx : (∑ i,(r*x i)^2)=r^2*(∑ i,(x i)^2) := by simp_rw [mul_pow,Finset.mul_sum]
  have hy : (∑ i,(s*y i)^2)=s^2*(∑ i,(y i)^2) := by simp_rw [mul_pow,Finset.mul_sum]
  have hb : (∑ l,∑ i,B l i*(r*x i)^2*(s*y l)^2)=r^2*s^2*(∑ l,∑ i,B l i*(x i)^2*(y l)^2) := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hxy : (∑ i,(r*x i)*(s*y i))=r*s*(∑ i,x i*y i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold rowQuartic
  rw [hx,hy,hb,hxy]
  ring

/-- No normalization restriction remains: the full real product-vector
quartic is nonnegative exactly when the row probability test holds. -/
theorem quartic_all_iff_probability (t : ℝ) (B : I → I → ℝ) :
    (∀ x y : I → ℝ,0≤rowQuartic t B x y) ↔
    (∀ p q : I → ℝ,prob p → prob q → rowProbability t B p q) := by
  rw [←quartic_unit_iff_probability]
  constructor
  · intro H x y _ _ _ _
    exact H x y
  · intro H x y
    apply le_trans _ (quartic_abs_le t B x y)
    let x' : I → ℝ := fun i => |x i|
    let y' : I → ℝ := fun i => |y i|
    change 0≤rowQuartic t B x' y'
    let u := Real.sqrt (∑ i,(x' i)^2)
    let v := Real.sqrt (∑ i,(y' i)^2)
    have hx0 (i : I) : 0≤x' i := abs_nonneg _
    have hy0 (i : I) : 0≤y' i := abs_nonneg _
    have hu2 : u^2=∑ i,(x' i)^2 := Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hv2 : v^2=∑ i,(y' i)^2 := Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hu0 : 0≤u := Real.sqrt_nonneg _
    have hv0 : 0≤v := Real.sqrt_nonneg _
    by_cases hu : u=0
    · have he (i : I) : x' i=0 := by
        have hh := Finset.single_le_sum (f:=fun i => (x' i)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        rw [←hu2,hu] at hh
        nlinarith
      simp [rowQuartic,he]
    by_cases hv : v=0
    · have he (i : I) : y' i=0 := by
        have hh := Finset.single_le_sum (f:=fun i => (y' i)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        rw [←hv2,hv] at hh
        nlinarith
      simp [rowQuartic,he]
    let X : I → ℝ := fun i => x' i/u
    let Y : I → ℝ := fun i => y' i/v
    have hX : (∑ i,(X i)^2)=1 := by
      unfold X
      simp_rw [div_pow,div_eq_mul_inv,←Finset.sum_mul,←hu2]
      field_simp [hu]
    have hY : (∑ i,(Y i)^2)=1 := by
      unfold Y
      simp_rw [div_pow,div_eq_mul_inv,←Finset.sum_mul,←hv2]
      field_simp [hv]
    have hh := H X Y (fun i => div_nonneg (hx0 i) hu0) (fun i => div_nonneg (hy0 i) hv0) hX hY
    have ex : (fun i => u*X i)=x' := by funext i; unfold X; field_simp [hu]
    have ey : (fun i => v*Y i)=y' := by funext i; unfold Y; field_simp [hv]
    have hscale := quartic_scale t B X Y u v
    rw [ex,ey] at hscale
    rw [hscale]
    positivity


/-- The actual three-column path with two repeated singleton rows
has a rational improving decoder at reference dimension two. The
two nontrivial row cones and both singleton conditions are exact. -/
theorem three_column_improving_cones :
    let t : ℝ := 1463/2000
    rowCone t (463/1000) 0 0 (641/1000) ∧
    rowCone t (359/1000) (297/2000) 0 (703/1000) ∧
    1≤t+537/2000 ∧
    (463:ℝ)/1000+537/2000+537/2000=1 ∧
    (641:ℝ)/1000+359/1000=1 ∧
    (297:ℝ)/1000+703/1000=1 ∧ t<Real.sqrt 3-1 := by
  dsimp only
  refine ⟨?_,?_,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  · unfold rowCone
    exact ⟨by norm_num,by norm_num,by norm_num,by norm_num,
      1463/2000,537/2000,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · unfold rowCone
    exact ⟨by norm_num,by norm_num,by norm_num,by norm_num,
      8023/10000,99/500,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · have hs := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
    have hb : 0≤Real.sqrt 3 := Real.sqrt_nonneg _
    nlinarith

theorem three_column_improving_resolvents :
    let t : ℝ := 1463/2000
    (∀ p : ℝ,0≤p → p≤1 →
      p/rowA t (463/1000) 0 p+(1-p)/rowD t 0 (641/1000) p≤1) ∧
    (∀ p : ℝ,0≤p → p≤1 →
      p/rowA t (359/1000) (297/2000) p+(1-p)/rowD t 0 (703/1000) p≤1) ∧
    t<Real.sqrt 3-1 := by
  exact ⟨(row_cone_iff_resolvent _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).1 three_column_improving_cones.1,
    (row_cone_iff_resolvent _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).1 three_column_improving_cones.2.1,
    three_column_improving_cones.2.2.2.2.2.2⟩

/-- The exact tangent remainder for the Schmidt resolvent term. -/
theorem schmidt_tangent_identity (t b x z : ℝ)
    (ht : 0<t) (hb : 0≤b) (hx : 0≤x) (hz : 0≤z) :
    z/(t+b*z)+t/(t+b*z)^2*(x-z)-x/(t+b*x)=
      t*b*(x-z)^2/((t+b*z)^2*(t+b*x)) := by
  have h1 : t+b*z≠0 := (show 0<t+b*z by positivity).ne'
  have h2 : t+b*x≠0 := (show 0<t+b*x by positivity).ne'
  field_simp [h1,h2]
  ring

/-- For every finite Schmidt probability list padded to rank r,
uniform rank-r coefficients maximize the exact scalar resolvent term. -/
theorem schmidt_uniform_upper (r : ℕ) (hr : 0<r) (t b : ℝ) (ht : 0<t) (hb : 0≤b)
    (lam : Fin r → ℝ) (hlam : ∀ i,0≤lam i) (hs : ∑ i,lam i=1) :
    (∑ i, lam i/(t+b*lam i))≤1/(t+b/(r:ℝ)) := by
  let z : ℝ := 1/(r:ℝ)
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hz : 0≤z := by unfold z; positivity
  have hc : 0<t+b*z := by positivity
  have hpt (i : Fin r) :
      lam i/(t+b*lam i)≤z/(t+b*z)+t/(t+b*z)^2*(lam i-z) := by
    have hh := schmidt_tangent_identity t b (lam i) z ht hb (hlam i) hz
    have hnn : 0≤t*b*(lam i-z)^2/((t+b*z)^2*(t+b*lam i)) := by positivity [hlam i]
    linarith
  have hsum := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => hpt i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,hs] at hsum
  have hzsum : (∑ _i : Fin r,z)=1 := by
    simp [z,hr'.ne']
  rw [hzsum,sub_self,mul_zero,add_zero] at hsum
  have he : (∑ _i : Fin r,z/(t+b*z))=1/(t+b/(r:ℝ)) := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp [z]
    field_simp [hr'.ne',hc.ne']
  rw [he] at hsum
  exact hsum

/-- For general branching multiplicities the unit-source route
coefficient is the diagonal identity, and the local weighted
Perron condition controls each cross coefficient. -/
theorem weighted_branch_coefficient (Ai Al vi vl ci nl k : ℝ)
    (hAi : Ai^2=ci) (hci : 0<ci) (hvi : 0<vi) (hnl : 0<nl) (hk : 0<k) :
    Ai*Ai*vi*vi/ci=vi^2 ∧
    (Ai*Al*vi*vl/(nl*k)≤vi^2 ↔ Ai*Al*vl≤nl*k*vi) := by
  constructor
  · calc
      _ = Ai^2*vi^2/ci := by ring
      _ = vi^2 := by rw [hAi]; field_simp [hci.ne']
  · rw [div_le_iff₀ (mul_pos hnl hk)]
    constructor
    · intro hh
      by_contra! h
      have hmul := mul_pos (sub_pos.mpr h) hvi
      nlinarith only [hmul,hh]
    · intro h
      have hmul := mul_le_mul_of_nonneg_right h hvi.le
      nlinarith only [hmul]

theorem weighted_branch_gain_iff (Ai Al vi vl nl k : ℝ)
    (hvi : 0<vi) (hnl : 0<nl) (hk : 0<k) :
    0<Ai*Al*vi*vl/(nl*k)-vi^2 ↔ nl*k*vi<Ai*Al*vl := by
  rw [sub_pos,lt_div_iff₀ (mul_pos hnl hk)]
  constructor
  · intro hh
    by_contra! hn
    have h := mul_le_mul_of_nonneg_right hn hvi.le
    nlinarith only [hh,h]
  · intro hh
    have h := mul_lt_mul_of_pos_right hh hvi
    nlinarith only [h]

/-- Uniform padded Schmidt spectra attain the preceding upper bound
exactly, including vanishing self-route mass. -/
theorem schmidt_uniform_attains (r : ℕ) (hr : 0<r) (t b : ℝ)
    (ht : 0<t) (hb : 0≤b) :
    let z : ℝ := 1/(r:ℝ)
    (∑ _i : Fin r,z)=1 ∧
    (∑ _i : Fin r,z/(t+b*z))=1/(t+b/(r:ℝ)) := by
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hc : 0<t+b/(r:ℝ) := by positivity
  dsimp only
  constructor
  · simp [hr'.ne']
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [hr'.ne',hc.ne']

/-- Exact simultaneous Schmidt elimination for an arbitrary finite
row with possibly different positive branching ranks and weights. -/
theorem row_schmidt_elimination (t : ℝ) (ht : 0<t)
    (p a n cross : I → ℝ) (r : I → ℕ)
    (hp : ∀ i,0≤p i) (ha : ∀ i,0≤a i) (hn : ∀ i,0<n i)
    (hc : ∀ i,0≤cross i) (hr : ∀ i,0<r i) :
    (∀ lam : (i : I) → Fin (r i) → ℝ,
      (∀ i s,0≤lam i s) → (∀ i,∑ s,lam i s=1) →
      (∑ i,p i*(∑ s,lam i s/(t+cross i+(a i*p i/n i)*lam i s)))≤1) ↔
    (∑ i,p i/(t+cross i+a i*p i/(n i*(r i:ℝ))))≤1 := by
  have harg (i : I) : 0<t+cross i := add_pos_of_pos_of_nonneg ht (hc i)
  have hb (i : I) : 0≤a i*p i/n i := div_nonneg (mul_nonneg (ha i) (hp i)) (hn i).le
  have hnorm (i : I) : (a i*p i/n i)/(r i:ℝ)=a i*p i/(n i*(r i:ℝ)) := by ring
  constructor
  · intro H
    let lam : (i : I) → Fin (r i) → ℝ := fun i _ => 1/(r i:ℝ)
    have hnonneg (i : I) (_s : Fin (r i)) : 0≤1/(r i:ℝ) := by positivity
    have hsum (i : I) : (∑ s,lam i s)=1 :=
      (schmidt_uniform_attains (r i) (hr i) (t+cross i) (a i*p i/n i) (harg i) (hb i)).1
    have h := H lam hnonneg hsum
    have he (i : I) : p i*(∑ s,lam i s/(t+cross i+(a i*p i/n i)*lam i s))=
        p i/(t+cross i+a i*p i/(n i*(r i:ℝ))) := by
      have hh := (schmidt_uniform_attains (r i) (hr i) (t+cross i) (a i*p i/n i) (harg i) (hb i)).2
      dsimp [lam] at *
      rw [hh,hnorm]
      ring
    simpa only [he] using h
  · intro H lam hnonneg hsum
    have he (i : I) : p i*(∑ s,lam i s/(t+cross i+(a i*p i/n i)*lam i s))≤
        p i/(t+cross i+a i*p i/(n i*(r i:ℝ))) := by
      have hh := schmidt_uniform_upper (r i) (hr i) (t+cross i) (a i*p i/n i)
        (harg i) (hb i) (lam i) (hnonneg i) (hsum i)
      have hh' := mul_le_mul_of_nonneg_left hh (hp i)
      rw [hnorm] at hh'
      simpa only [mul_one_div] using hh'
    exact (Finset.sum_le_sum (fun i _ => he i)).trans H

end
end IncidenceRecoveryCone
#print axioms IncidenceRecoveryCone.row_affine_residual
#print axioms IncidenceRecoveryCone.row_determinant
#print axioms IncidenceRecoveryCone.row_cone_iff_minors
#print axioms IncidenceRecoveryCone.row_cone_iff_resolvent
#print axioms IncidenceRecoveryCone.quartic_unit_iff_probability
#print axioms IncidenceRecoveryCone.quartic_abs_le
#print axioms IncidenceRecoveryCone.quartic_scale
#print axioms IncidenceRecoveryCone.quartic_all_iff_probability
#print axioms IncidenceRecoveryCone.three_column_improving_cones
#print axioms IncidenceRecoveryCone.three_column_improving_resolvents
#print axioms IncidenceRecoveryCone.schmidt_tangent_identity
#print axioms IncidenceRecoveryCone.schmidt_uniform_upper
#print axioms IncidenceRecoveryCone.weighted_branch_coefficient
#print axioms IncidenceRecoveryCone.weighted_branch_gain_iff
#print axioms IncidenceRecoveryCone.schmidt_uniform_attains
#print axioms IncidenceRecoveryCone.row_schmidt_elimination
