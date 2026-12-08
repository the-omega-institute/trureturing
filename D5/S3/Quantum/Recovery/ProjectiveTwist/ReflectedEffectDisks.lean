/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/ReflectedEffectDisks
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/ReflectedEffectDisks
   mirror-E: none(waiver:calibrated-effect-positivity-gate)
   anchors: []
   utility: none
   digest: The full four-dimensional positivity sandwich of a reflected calibrated tester is equivalent to one scalar interval and two disks. -/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
namespace RTReflectedEffectDisks
local notation "𝒞" => starRingEnd ℂ

abbrev QMat := Fin 4 → Fin 4 → ℂ

def act (M : QMat) (v : Fin 4 → ℂ) (i : Fin 4) : ℂ := ∑ j, M i j*v j

def qform (M : QMat) (x y : Fin 4 → ℂ) : ℂ := ∑ i, 𝒞 (x i)*act M y i

def ones : Fin 4 → ℂ := fun _ => 1

def Herm (M : QMat) := ∀ i j, M i j=𝒞 (M j i)

def PSD (M : QMat) := ∀ (x : Fin 4 → ℂ), 0≤(qform M x x).re

def onPair (u v : ℂ) (i : Fin 4) : ℂ := if i=0 then u else if i=1 then v else 0

def diskForm (d : ℝ) (z x y : ℂ) : ℝ :=
    d*(Complex.normSq x+Complex.normSq y)+2*(𝒞 x*z*y).re

private theorem disk_expand (d : ℝ) (z x y : ℂ) :
    d*diskForm d z x y =
      Complex.normSq ((d:ℂ)*x+z*y)+(d^2-Complex.normSq z)*Complex.normSq y := by
  simp only [diskForm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem disk_iff (d : ℝ) (z : ℂ) :
    (∀ x y, 0≤diskForm d z x y) ↔ 0≤d ∧ Complex.normSq z≤d^2 := by
  constructor
  · intro h
    have hd : 0≤d := by simpa [diskForm] using h 1 0
    refine ⟨hd,?_⟩
    by_cases h0 : d=0
    · subst d
      have hh := h (-z) 1
      simp [diskForm,Complex.mul_re,Complex.normSq_apply] at hh ⊢
      nlinarith only [hh]
    · have hp : 0<d := lt_of_le_of_ne hd (Ne.symm h0)
      have hh := mul_nonneg hd (h (-z) (d:ℂ))
      rw [disk_expand] at hh
      have he : (d:ℂ)*(-z)+z*(d:ℂ)=0 := by ring
      rw [he,Complex.normSq_zero,zero_add] at hh
      have hsq : 0<Complex.normSq (d:ℂ) := by
        rw [Complex.normSq_apply]
        simp [h0]
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hh hsq)
  · rintro ⟨hd,hs⟩ x y
    by_cases h0 : d=0
    · subst d
      have hn : z=0 := by
        have hv : Complex.normSq z=0 := by
          have h := Complex.normSq_nonneg z
          nlinarith only [hs,h]
        exact Complex.normSq_eq_zero.mp hv
      simp [hn,diskForm]
    · have hp : 0<d := lt_of_le_of_ne hd (Ne.symm h0)
      have hh : 0≤d*diskForm d z x y := by
        rw [disk_expand]
        exact add_nonneg (Complex.normSq_nonneg _) (mul_nonneg (sub_nonneg.mpr hs) (Complex.normSq_nonneg _))
      exact nonneg_of_mul_nonneg_right hh hp

private theorem act_sub (M : QMat) (x y : Fin 4 → ℂ) (i : Fin 4) :
    act M (fun j => x j-y j) i=act M x i-act M y i := by
  simp [act,mul_sub,Finset.sum_sub_distrib]

private theorem qform_sub_left (M : QMat) (x y z : Fin 4 → ℂ) :
    qform M (fun j => x j-y j) z=qform M x z-qform M y z := by
  simp [qform,map_sub,sub_mul,Finset.sum_sub_distrib]

private theorem qform_conj (M : QMat) (x y : Fin 4 → ℂ) (hM : Herm M) :
    𝒞 (qform M x y)=qform M y x := by
  simp only [qform,act,Finset.mul_sum,map_sum,map_mul,Complex.conj_conj]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [←hM i j]
  ring

private theorem qform_const_phase_null (M : QMat) (q : Fin 4 → ℂ)
    (he : ∀ i, act M ones i=0) (hq : ∀ i, act M q i=0)
    (a b : ℂ) (z : Fin 4 → ℂ) :
    qform M z (fun j => a+b*q j)=0 := by
  have h (i : Fin 4) : act M (fun j => a+b*q j) i=0 := calc
    _ = a*act M ones i+b*act M q i := by
      simp only [act,ones,mul_one,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by simp [he,hq]
  simp [qform,h]

theorem principal_pair_iff (M : QMat) (q : Fin 4 → ℂ) (hM : Herm M)
    (he : ∀ i, act M ones i=0) (hq : ∀ i, act M q i=0) (h23 : q 2≠q 3) :
    PSD M ↔ ∀ u v, 0≤(qform M (onPair u v) (onPair u v)).re := by
  constructor
  · intro h u v
    exact h _
  · intro h x
    let b := (x 2-x 3)/(q 2-q 3)
    let a := x 2-b*q 2
    let z (j : Fin 4) := a+b*q j
    let r (j : Fin 4) := x j-z j
    have hr2 : r 2=0 := by simp [r,z,a]
    have hr3 : r 3=0 := by
      have hb : b*(q 2-q 3)=x 2-x 3 := by
        unfold b
        exact div_mul_cancel₀ _ (sub_ne_zero.mpr h23)
      dsimp [r,z,a]
      linear_combination hb
    have hr : r=onPair (r 0) (r 1) := by
      funext j
      fin_cases j <;> simp [onPair,hr2,hr3]
    have hn (i : Fin 4) : act M z i=0 := by
      change act M (fun j => a+b*q j) i=0
      calc
        _ = a*act M ones i+b*act M q i := by
          simp only [act,ones,mul_one,Finset.mul_sum,←Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = 0 := by simp [he,hq]
    have hact (i : Fin 4) : act M r i=act M x i := by
      unfold r
      rw [act_sub,hn,sub_zero]
    have hz : qform M z x=0 := by
      have hzx := qform_conj M x z hM
      have hz' : qform M x z=0 := by simp [qform,hn]
      rw [hz',map_zero] at hzx
      exact hzx.symm
    have hc : qform M r r=qform M x x := calc
      _ = qform M r x := by simp [qform,hact]
      _ = _ := by
        unfold r
        rw [qform_sub_left,hz,sub_zero]
    have hh := h (r 0) (r 1)
    rwa [←hr,hc] at hh

private theorem qform_sub_right (M : QMat) (x y z : Fin 4 → ℂ) :
    qform M x (fun j => y j-z j)=qform M x y-qform M x z := by
  simp [qform,act_sub,mul_sub,Finset.sum_sub_distrib]

private theorem qform_mul_right (M : QMat) (x y : Fin 4 → ℂ) (a : ℂ) :
    qform M x (fun j => a*y j)=a*qform M x y := by
  simp only [qform,act,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem qform_mul_left (M : QMat) (x y : Fin 4 → ℂ) (a : ℂ) :
    qform M (fun j => a*x j) y=𝒞 a*qform M x y := by
  simp only [qform,map_mul,←mul_assoc,Finset.mul_sum]

def outer (v : Fin 4 → ℂ) : QMat := fun i j => v i*𝒞 (v j)

def subM (M N : QMat) : QMat := fun i j => M i j-N i j

private theorem qform_subM (M N : QMat) (x y : Fin 4 → ℂ) :
    qform (subM M N) x y=qform M x y-qform N x y := by
  simp [qform,act,subM,sub_mul,mul_sub,Finset.sum_sub_distrib]

private theorem qform_outer (v x : Fin 4 → ℂ) :
    qform (outer v) x x =
      (∑ i, 𝒞 (x i)*v i)*(∑ j, 𝒞 (v j)*x j) := by
  simp only [qform,act,outer,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem qform_outer_of_action (M : QMat) (q x : Fin 4 → ℂ) (hM : Herm M) :
    qform (outer (act M q)) x x = (qform M x q)*(qform M q x) := by
  rw [qform_outer]
  have hc := qform_conj M x q hM
  rw [←hc]
  simp [qform,map_sum,map_mul,mul_comm]

/-- Subtracting the saturated rank-one component changes neither the remaining
    positivity question nor the exact semidefinite boundary. -/
theorem saturated_subtraction (M : QMat) (q : Fin 4 → ℂ) (hM : Herm M)
    (hu : qform M q q=1) : PSD M ↔ PSD (subM M (outer (act M q))) := by
  constructor
  · intro h x
    let z := qform M q x
    let r (j : Fin 4) := x j-z*q j
    have hr : qform M r r=qform M x x-qform (outer (act M q)) x x := by
      dsimp only [r]
      rw [qform_sub_left,qform_sub_right,qform_sub_right,qform_mul_right,
        qform_mul_right,qform_mul_left,qform_mul_left,hu,mul_one,
        qform_outer_of_action _ _ _ hM]
      have hc : 𝒞 z=qform M x q := qform_conj M q x hM
      rw [hc]
      dsimp only [z]
      ring
    rw [qform_subM,←hr]
    exact h r
  · intro h x
    have hr := h x
    rw [qform_subM,Complex.sub_re] at hr
    have hps : 0≤(qform (outer (act M q)) x x).re := by
      rw [qform_outer_of_action _ _ _ hM,←qform_conj M q x hM]
      simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
      nlinarith only [sq_nonneg (qform M q x).re,sq_nonneg (qform M q x).im]
    linarith only [hr,hps]

private theorem act_subM (M N : QMat) (x : Fin 4 → ℂ) (i : Fin 4) :
    act (subM M N) x i=act M x i-act N x i := by
  simp [act,subM,sub_mul,Finset.sum_sub_distrib]

private theorem act_outer (v x : Fin 4 → ℂ) (i : Fin 4) :
    act (outer v) x i=v i*(∑ j, 𝒞 (v j)*x j) := by
  simp [act,outer,Finset.mul_sum,mul_assoc]

private theorem dual_herm (M N : QMat) (hM : Herm M) (hN : Herm N) :
    Herm (subM M N) := by
  intro i j
  simp only [subM,map_sub]
  rw [←hM i j,←hN i j]

private theorem outer_herm (v : Fin 4 → ℂ) : Herm (outer v) := by
  intro i j
  simp only [outer,map_mul,Complex.conj_conj]
  ring

def diagonal (p : Fin 4 → ℝ) : QMat := fun i j => if i=j then (p i:ℂ) else 0

private theorem act_diag (p : Fin 4 → ℝ) (x : Fin 4 → ℂ) (i : Fin 4) :
    act (diagonal p) x i=(p i:ℂ)*x i := by
  simp [act,diagonal,ite_mul]

private theorem diag_herm (p : Fin 4 → ℝ) : Herm (diagonal p) := by
  intro i j
  by_cases h : i=j
  · subst j
    simp [diagonal]
  · simp [diagonal,h,Ne.symm h]

/-- In four dimensions the exact positivity sandwich after the two
    norming equations is equivalent to testing one block from each side. -/
theorem calibrated_pair_gate (S : QMat) (p : Fin 4 → ℝ) (q : Fin 4 → ℂ)
    (hS : Herm S) (hp : ∑ i, (p i:ℂ)=1)
    (hunit : ∀ i, 𝒞 (q i)*q i=1) (hbal : ∑ i, (p i:ℂ)*q i=0)
    (he : ∀ i, act S ones i=(p i:ℂ))
    (hq : ∀ i, act S q i=0) (h23 : q 2≠q 3) :
    let D := diagonal p
    let P := fun i => (p i:ℂ)
    let v := fun i => (p i:ℂ)*q i
    let R := subM S (outer P)
    let U := subM (subM D S) (outer v)
    (PSD S ∧ PSD (subM D S)) ↔
      (∀ u v, 0≤(qform R (onPair u v) (onPair u v)).re) ∧
      (∀ u v, 0≤(qform U (onPair u v) (onPair u v)).re) := by
  let D := diagonal p
  let T := subM D S
  let P := fun i => (p i:ℂ)
  let v := fun i => (p i:ℂ)*q i
  let R := subM S (outer P)
  let U := subM T (outer v)
  change (PSD S ∧ PSD T) ↔ _ 
  have hT : Herm T := dual_herm D S (diag_herm p) hS
  have hte (i : Fin 4) : act T ones i=0 := by simp [T,D,act_subM,act_diag,he,ones]
  have htq (i : Fin 4) : act T q i=v i := by simp [T,D,v,act_subM,act_diag,hq]
  have hes : qform S ones ones=1 := by simpa [qform,ones,he] using hp
  have hqt : qform T q q=1 := calc
    _ = ∑ i, (p i:ℂ) := by
      simp only [qform,htq,v]
      apply Finset.sum_congr rfl
      intro i _
      rw [←mul_assoc,mul_comm (𝒞 (q i)),mul_assoc,hunit,mul_one]
    _ = 1 := hp
  have hconj : ∑ i, 𝒞 (v i)=0 := by
    simpa [v,map_sum,map_mul] using congrArg (fun z : ℂ => 𝒞 z) hbal
  have hnorm : ∑ i, 𝒞 (v i)*q i=1 := calc
    _ = ∑ i, (p i:ℂ) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [v,mul_assoc,hunit]
    _ = 1 := hp
  have hre (i : Fin 4) : act R ones i=0 := by
    simp [R,P,act_subM,act_outer,he,ones,hp]
  have hrq (i : Fin 4) : act R q i=0 := by
    simp [R,P,act_subM,act_outer,hq,hbal]
  have hue (i : Fin 4) : act U ones i=0 := by
    simp [U,act_subM,act_outer,hte,ones,hconj]
  have huq (i : Fin 4) : act U q i=0 := by
    simp [U,act_subM,act_outer,htq,hnorm]
  have hsr : PSD S ↔ PSD R := by
    have hh : act S ones=P := funext he
    simpa [R,hh] using saturated_subtraction S ones hS hes
  have htu : PSD T ↔ PSD U := by
    have hh : act T q=v := funext htq
    simpa [U,hh] using saturated_subtraction T q hT hqt
  rw [hsr,htu,principal_pair_iff R q (dual_herm S _ hS (outer_herm P)) hre hrq h23,
    principal_pair_iff U q (dual_herm T _ hT (outer_herm v)) hue huq h23]

theorem pair_form_as_disk (M : QMat) (d : ℝ) (z : ℂ)
    (h00 : M 0 0=(d:ℂ)) (h11 : M 1 1=(d:ℂ)) (h01 : M 0 1=z)
    (h10 : M 1 0=𝒞 z) (u v : ℂ) :
    (qform M (onPair u v) (onPair u v)).re=diskForm d z u v := by
  simp only [qform,act,Fin.sum_univ_four,onPair]
  norm_num [h00,h11,h01,h10,diskForm,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  ring

theorem pair_disk_gate (M : QMat) (d : ℝ) (z : ℂ)
    (h00 : M 0 0=(d:ℂ)) (h11 : M 1 1=(d:ℂ)) (h01 : M 0 1=z)
    (h10 : M 1 0=𝒞 z) :
    (∀ u v, 0≤(qform M (onPair u v) (onPair u v)).re) ↔
      0≤d ∧ Complex.normSq z≤d^2 := by
  simpa only [pair_form_as_disk M d z h00 h11 h01 h10] using (disk_iff d z)

theorem clear_disk_denominator {L d : ℝ} (z : ℂ) (hL : 0<L) :
    (0≤d/L ∧ Complex.normSq (z/(L:ℂ))≤(d/L)^2) ↔
      (0≤d ∧ Complex.normSq z≤d^2) := by
  have hn : 0<L^2 := by positivity
  rw [le_div_iff₀ hL,zero_mul, map_div₀,div_pow,Complex.normSq_ofReal,←pow_two L]
  exact and_congr_right (fun _ => div_le_div_iff_of_pos_right hn)

theorem phase_free_second_disk {d δ L w : ℝ} (K z u : ℂ)
    (hδ : 0<δ) (hK : K=(1-(δ:ℂ))+(δ:ℂ)*u) :
    Complex.normSq (z+(L*w^2:ℝ)*u)≤d^2 ↔
      Complex.normSq ((δ:ℂ)*z+(L*w^2:ℝ)*(K-(1-(δ:ℂ))))≤(δ*d)^2 := by
  have he : (δ:ℂ)*z+(L*w^2:ℝ)*(K-(1-(δ:ℂ))) =
      (δ:ℂ)*(z+(L*w^2:ℝ)*u) := by rw [hK]; ring
  rw [he,map_mul,Complex.normSq_ofReal,←pow_two δ,mul_pow,mul_le_mul_iff_right₀ (sq_pos_of_pos hδ)]



/-- The actual coherent Gram entry replaces the remaining phase product. Once
    the calibrated row equations hold, the real interval and two disks exactly
    decide the full four-dimensional PSD sandwich, including its endpoints. -/
theorem coherent_effect_gate (S : QMat) (K x : ℂ) (p : Fin 4 → ℝ) (q : Fin 4 → ℂ)
    (L w y δ : ℝ) (hL : 0<L) (hδ : 0<δ)
    (hK : K=(1-(δ:ℂ))+(δ:ℂ)*(q 0*𝒞 (q 1)))
    (h00 : S 0 0=(w:ℂ)-(y:ℂ)/(L:ℂ)) (h11 : S 1 1=(w:ℂ)-(y:ℂ)/(L:ℂ))
    (h01 : S 0 1=x/(L:ℂ)) (hp0 : p 0=w) (hp1 : p 1=w)
    (hp : ∑ i, (p i:ℂ)=1)
    (hunit : ∀ i, 𝒞 (q i)*q i=1) (hbal : ∑ i, (p i:ℂ)*q i=0)
    (h23 : q 2≠q 3) (hS : Herm S)
    (he : ∀ i, act S ones i=(p i:ℂ)) (hq : ∀ i, act S q i=0) :
    (PSD S ∧ PSD (subM (diagonal p) S)) ↔
      (L*w^2≤y ∧ y≤L*(w-w^2)) ∧
      Complex.normSq (x-(L*w^2:ℝ))≤(L*(w-w^2)-y)^2 ∧
      Complex.normSq ((δ:ℂ)*x+(L*w^2:ℝ)*(K-(1-(δ:ℂ))))≤(δ*(y-L*w^2))^2 := by
  let D := diagonal p
  let v i := (p i:ℂ)*q i
  let R := subM S (outer (fun i => (p i:ℂ)))
  let U := subM (subM D S) (outer v)
  let d₁ := L*(w-w^2)-y
  let d₂ := y-L*w^2
  let z₁ := x-(L*w^2:ℝ)
  let z₂ := x+(L*w^2:ℝ)*(q 0*𝒞 (q 1))
  have hn : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
  have ht : Herm (subM D S) := dual_herm D S (diag_herm p) hS
  have hr : Herm R := dual_herm S _ hS (outer_herm _)
  have hu : Herm U := dual_herm _ _ ht (outer_herm _)
  have hq' (i : Fin 4) : q i*𝒞 (q i)=1 := by rw [mul_comm,hunit]
  have rdiag (i : Fin 4) (hi : S i i=(w:ℂ)-(y:ℂ)/(L:ℂ)) (hpi : p i=w) :
      R i i=((d₁/L:ℝ):ℂ) := by
    simp [R,subM,outer,hi,hpi,d₁]
    field_simp
    ring
  have udiag (i : Fin 4) (hi : S i i=(w:ℂ)-(y:ℂ)/(L:ℂ)) (hpi : p i=w) :
      U i i=((d₂/L:ℝ):ℂ) := by
    have heq : (w:ℂ)*q i*(w*𝒞 (q i))=(w:ℂ)^2 := by
      calc
        _ = (w:ℂ)^2*(q i*𝒞 (q i)) := by ring
        _ = _ := by rw [hq',mul_one]
    simp [U,D,v,subM,outer,diagonal,hi,hpi,d₂,heq]
    field_simp
  have r01 : R 0 1=z₁/(L:ℂ) := by
    norm_num [R,subM,outer,h01,hp0,hp1,z₁]
    field_simp
  have u01 : U 0 1=(-z₂)/(L:ℂ) := by
    norm_num [U,D,v,subM,outer,diagonal,h01,hp0,hp1,z₂]
    field_simp
    ring
  have r10 : R 1 0=𝒞 (z₁/(L:ℂ)) := by rw [hr 1 0,r01]
  have u10 : U 1 0=𝒞 ((-z₂)/(L:ℂ)) := by rw [hu 1 0,u01]
  have h1 := calibrated_pair_gate S p q hS hp hunit hbal he hq h23
  change (PSD S ∧ PSD (subM D S)) ↔
    (∀ a b, 0≤(qform R (onPair a b) (onPair a b)).re) ∧
    (∀ a b, 0≤(qform U (onPair a b) (onPair a b)).re) at h1
  rw [h1,pair_disk_gate R _ _ (rdiag 0 h00 hp0) (rdiag 1 h11 hp1) r01 r10,
    pair_disk_gate U _ _ (udiag 0 h00 hp0) (udiag 1 h11 hp1) u01 u10,
    clear_disk_denominator z₁ hL,clear_disk_denominator (-z₂) hL,Complex.normSq_neg]
  have hphase := phase_free_second_disk (d:=d₂) (L:=L) (w:=w) K x (q 0*𝒞 (q 1)) hδ hK
  change Complex.normSq z₂≤d₂^2 ↔ _ at hphase
  rw [hphase]
  simp only [d₁,d₂,z₁,sub_nonneg]
  tauto

end RTReflectedEffectDisks
