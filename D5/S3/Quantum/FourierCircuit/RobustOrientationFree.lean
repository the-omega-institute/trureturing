/- GID: D5/S3/Quantum/FourierCircuit/RobustOrientationFree
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/RobustOrientationFree
   mirror-E: none(waiver:literal-common-c3-robust-gram-geometry)
   anchors: []
   utility: none
   digest: Finite model Gram stability identity and orientation-free robust Bell margin. -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
namespace D5.S3.Quantum.FourierCircuit.RobustOrientationFree

def Fprod (G H : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ i, ∑ j, G i j * H i j

def dot (u v : Fin 4 → ℝ) : ℝ := ∑ i, u i * v i

def outer (u : Fin 4 → ℝ) (i j : Fin 4) : ℝ := u i * u j

def eye (i j : Fin 4) : ℝ := if i=j then 1 else 0

noncomputable def model (n v : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  (3/2) * (eye i j - outer n i j) - (1/2)*outer v i j

theorem outer_pair (u v : Fin 4 → ℝ) :
    Fprod (outer u) (outer v) = (dot u v)^2 := by
  simp only [Fprod,outer,dot,pow_two,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem eye_trace (G : Fin 4 → Fin 4 → ℝ) :
    Fprod G eye = ∑ i, G i i := by
  simp [Fprod,eye,Fin.sum_univ_four]

theorem fprod_symm (G H : Fin 4 → Fin 4 → ℝ) : Fprod G H = Fprod H G := by
  unfold Fprod
  simp only [mul_comm]

theorem model_cross (G : Fin 4 → Fin 4 → ℝ) (n v : Fin 4 → ℝ) :
    Fprod G (model n v) =
      (3/2)*(Fprod G eye-Fprod G (outer n))-(1/2)*Fprod G (outer v) := by
  simp only [Fprod,model,Fin.sum_univ_four]
  ring

theorem model_norm (n v : Fin 4 → ℝ)
    (hn : dot n n=1) (hv : dot v v=1) (ho : dot n v=0) :
    Fprod (model n v) (model n v) = 11/2 := by
  have hov : dot v n=0 := by
    simpa only [dot,mul_comm] using ho
  have et : Fprod eye eye=4 := by
    rw [eye_trace]
    simp [eye]
  have nt : Fprod (outer n) eye=1 := by
    rw [eye_trace]
    exact hn
  have vt : Fprod (outer v) eye=1 := by
    rw [eye_trace]
    exact hv
  rw [model_cross, fprod_symm (model n v) eye,
    fprod_symm (model n v) (outer n),fprod_symm (model n v) (outer v)]
  simp only [model_cross, fprod_symm eye (outer n),fprod_symm eye (outer v),
    et,nt,vt,outer_pair,hn,hv,ho,hov]
  norm_num

theorem defect_expand (G H : Fin 4 → Fin 4 → ℝ) :
    Fprod (fun i j => G i j-H i j) (fun i j => G i j-H i j)
    = Fprod G G - 2*Fprod G H+Fprod H H := by
  unfold Fprod
  rw [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem actual_model_defect (G : Fin 4 → Fin 4 → ℝ) (n v : Fin 4 → ℝ)
    (hn : dot n n=1) (hv : dot v v=1) (ho : dot n v=0)
    (ht : ∑ i,G i i=4) (hk : Fprod G (outer n)=0) :
    Fprod (fun i j=>G i j-model n v i j) (fun i j=>G i j-model n v i j)
    = Fprod G G-13/2+Fprod G (outer v) := by
  rw [defect_expand,model_cross,model_norm n v hn hv ho,eye_trace,ht,hk]
  ring

theorem three_defects (q0 q1 q2 r0 r1 r2 e0 e1 e2 : ℝ)
    (h0 : e0=q0-13/2+r0) (h1 : e1=q1-13/2+r1)
    (h2 : e2=q2-13/2+r2) (hr : r0+r1+r2=3) :
    e0+e1+e2=q0+q1+q2-33/2 := by linarith

theorem lower_amgm_identity (a b : ℝ) (ha : 0≤1-a) (hb : 0≤1-b)
    (h : Real.sqrt (1-a)+Real.sqrt (1-b) ≠ 0) :
    Real.sqrt (1-a)*Real.sqrt (1-b) =
      1-(a+b)/2-(a-b)^2/(2*(Real.sqrt (1-a)+Real.sqrt (1-b))^2) := by
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  field_simp
  nlinarith only [h1,h2,
    congrArg (fun z : ℝ=>z^2) (show a-b=(Real.sqrt (1-b))^2-(Real.sqrt (1-a))^2 by linarith)]

theorem lower_amgm_bound (a b e : ℝ) (ha : a≤e) (hb : b≤e) (he : e<1) :
    1-(a+b)/2-(a-b)^2/(8*(1-e)) ≤
      Real.sqrt (1-a)*Real.sqrt (1-b) := by
  have h0 : 0<1-e := by linarith
  have h1 : 0≤1-a := by linarith
  have h2 : 0≤1-b := by linarith
  have u := Real.sqrt_le_sqrt (show 1-e≤1-a by linarith)
  have v := Real.sqrt_le_sqrt (show 1-e≤1-b by linarith)
  have hp : 0<Real.sqrt (1-e) := Real.sqrt_pos.2 h0
  have hd : 0<Real.sqrt (1-a)+Real.sqrt (1-b) := by linarith
  have factor : 8*(1-e)≤2*(Real.sqrt (1-a)+Real.sqrt (1-b))^2 := by
    have hm := mul_nonneg (show 0≤Real.sqrt (1-a)+Real.sqrt (1-b)-2*Real.sqrt (1-e) by linarith)
        (show 0≤Real.sqrt (1-a)+Real.sqrt (1-b)+2*Real.sqrt (1-e) by linarith)
    nlinarith only [hm, Real.sq_sqrt h0.le]
  have q := div_le_div_of_nonneg_left (sq_nonneg (a-b)) (show 0<8*(1-e) by linarith) factor
  rw [lower_amgm_identity a b h1 h2 hd.ne']
  linarith

theorem upper_amgm (a b : ℝ) (ha : 0≤1+a) (hb : 0≤1+b) :
    Real.sqrt (1+a)*Real.sqrt (1+b)≤1+(a+b)/2 := by
  nlinarith only [Real.sq_sqrt ha,Real.sq_sqrt hb,
    sq_nonneg (Real.sqrt (1+a)-Real.sqrt (1+b))]

theorem scalar_margin (δ a b c d : ℝ) (hδ : 0≤δ) (hδ' : δ≤9/200)
    (ha : a≤5/2*Real.sqrt (3*δ))
    (hb : b≤15*δ/(16*(1-Real.sqrt δ)))
    (hc : c≤3/2*Real.sqrt (2*δ))
    (hd : d≤3/2*δ*Real.sqrt (2/3)) :
    6<15/2-a-b-c-d := by
  have s1 := Real.sq_sqrt (show 0≤3*δ by linarith)
  have s2 := Real.sq_sqrt hδ
  have s3 := Real.sq_sqrt (show 0≤2*δ by linarith)
  have s4 := Real.sq_sqrt (by norm_num : (0:ℝ)≤2/3)
  have u1 : Real.sqrt (3*δ)<368/1000 := by
    nlinarith [Real.sqrt_nonneg (3*δ)]
  have u2 : Real.sqrt δ<213/1000 := by
    nlinarith [Real.sqrt_nonneg δ]
  have u3 : Real.sqrt (2*δ)≤3/10 := by
    nlinarith [Real.sqrt_nonneg (2*δ)]
  have u4 : Real.sqrt (2/3)<817/1000 := by
    nlinarith [Real.sqrt_nonneg (2/3)]
  have bcap : b≤54/1000 := by
    have den : 0<16*(1-Real.sqrt δ) := by linarith
    apply le_trans hb
    apply (div_le_iff₀ den).2
    linarith
  have dcap : d≤56/1000 := by
    apply le_trans hd
    have hmul := mul_le_mul_of_nonneg_left u4.le hδ
    nlinarith only [hmul,hδ']
  linarith

#print axioms actual_model_defect
#print axioms three_defects
#print axioms lower_amgm_identity
#print axioms lower_amgm_bound
#print axioms upper_amgm
#print axioms scalar_margin
end D5.S3.Quantum.FourierCircuit.RobustOrientationFree
