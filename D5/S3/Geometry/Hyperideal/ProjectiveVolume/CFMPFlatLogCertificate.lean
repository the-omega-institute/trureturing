/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPFlatLogCertificate
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPFlatLogCertificate
   mirror-E: none(waiver:flat-packet-log-incidence)
   anchors: []
   utility: none
   digest: Flat packet log-incidence and exact decade construction. -/
import D5.S3.Geometry.Hyperideal.CFMPAnisotropicAngleCorners
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open scoped BigOperators
noncomputable section
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPFlatLogCertificate
open D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
open D5.S3.Geometry.Hyperideal.CFMPAnisotropicAngleCorners

theorem flat_cross_products (r a b o c d : ℝ)
    (hr : 1<r) (ha : 1<a) (hb : 1<b) (ho : 1<o) (hc : 1<c) (hd : 1<d)
    (hflat : rawCos r a b o c d ≤ -1) :
    a*c+b*d < r*o := by
  obtain ⟨⟨h1,h2⟩,_⟩ := original_cosine_interface r a b o c d hr ha hb ho hc hd
  have hh := Real.sqrt_pos.mpr (mul_pos h1 h2)
  unfold rawCos at hflat
  have hn := (div_le_iff₀ hh).1 hflat
  unfold N at hn
  by_contra! h
  have hx := mul_nonneg (show 0≤r by linarith) (sub_nonneg.mpr h)
  nlinarith only [hn,hh,hx,mul_pos (show 0<a by linarith) (show 0<b by linarith),
    mul_pos (show 0<c by linarith) (show 0<d by linarith),ho]

theorem flat_log_gap (r a b o c d : ℝ)
    (hr : 1<r) (ha : 1<a) (hb : 1<b) (ho : 1<o) (hc : 1<c) (hd : 1<d)
    (hflat : rawCos r a b o c d ≤ -1) :
    Real.log 4 + Real.log a + Real.log b + Real.log c + Real.log d <
      2*(Real.log r + Real.log o) := by
  have hp := flat_cross_products r a b o c d hr ha hb ho hc hd hflat
  have hA : 0<a*c := mul_pos (by linarith) (by linarith)
  have hB : 0<b*d := mul_pos (by linarith) (by linarith)
  have hR : 0<r*o := mul_pos (by linarith) (by linarith)
  have hsq : 4*(a*c)*(b*d) < (r*o)*(r*o) := by
    nlinarith only [sq_nonneg (a*c-b*d), mul_pos (sub_pos.mpr hp)
      (show 0<r*o+(a*c+b*d) by linarith)]
  have hl := Real.strictMonoOn_log (show 4*(a*c)*(b*d)∈Set.Ioi 0 by exact mul_pos (mul_pos (by norm_num) hA) hB)
    (show (r*o)*(r*o)∈Set.Ioi 0 by exact mul_pos hR hR) hsq
  rw [Real.log_mul (by positivity : 4*(a*c) ≠ 0) hB.ne',
      Real.log_mul (by norm_num : (4:ℝ) ≠ 0) hA.ne',
      Real.log_mul (by linarith : a ≠ 0) (by linarith : c ≠ 0),
      Real.log_mul (by linarith : b ≠ 0) (by linarith : d ≠ 0),
      Real.log_mul hR.ne' hR.ne',
      Real.log_mul (by linarith : r ≠ 0) (by linarith : o ≠ 0)] at hl
  linarith


variable {T E : Type*} [Fintype E] [DecidableEq E]

/-- Positive coefficients record two copies of each activated opposite
slot, negative coefficients each of the four inactive slots. -/
def row (r a b o c d : T → E) (t : T) (e : E) : ℝ :=
    2*((if r t=e then 1 else 0)+(if o t=e then 1 else 0))
    -((if a t=e then 1 else 0)+(if b t=e then 1 else 0)+
      (if c t=e then 1 else 0)+(if d t=e then 1 else 0))

theorem row_eval (r a b o c d : T → E) (t : T) (v : E → ℝ) :
    (∑ e, row r a b o c d t e * v e) =
    2*(v (r t)+v (o t))-(v (a t)+v (b t)+v (c t)+v (d t)) := by
  simp only [row,sub_mul,add_mul,mul_assoc,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum]
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

/-- Arbitrary nonnegative weights on the proposed flat cells give an
exact logarithmic lower bound on the weighted owner deficiency. -/
theorem weighted_flat_log_gap (F : Finset T) (r a b o c d : T → E)
    (x : E → ℝ) (hx : ∀ e, 1<x e) (w : T → ℝ)
    (hw : ∀ t ∈ F, 0≤w t) (hwpos : ∃ t ∈ F, 0<w t)
    (hflat : ∀ t ∈ F,
      rawCos (x (r t)) (x (a t)) (x (b t)) (x (o t)) (x (c t)) (x (d t)) ≤ -1) :
    (∑ t ∈ F, w t)*Real.log 4 <
      ∑ e, (∑ t ∈ F, w t * row r a b o c d t e)*Real.log (x e) := by
  have hlocal (t : T) (ht : t∈F) :
      Real.log 4 < ∑ e, row r a b o c d t e * Real.log (x e) := by
    rw [row_eval]
    have h := flat_log_gap _ _ _ _ _ _ (hx _) (hx _) (hx _) (hx _) (hx _) (hx _) (hflat t ht)
    linarith
  rw [Finset.sum_mul]
  have he : (∑ e, (∑ t ∈ F, w t * row r a b o c d t e)*Real.log (x e)) =
      ∑ t ∈ F, w t * (∑ e, row r a b o c d t e * Real.log (x e)) := by
    simp_rw [Finset.sum_mul, mul_assoc, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he]
  apply Finset.sum_lt_sum
  · intro t ht
    exact mul_le_mul_of_nonneg_left (hlocal t ht).le (hw t ht)
  · obtain ⟨t,ht,hwt⟩ := hwpos
    exact ⟨t,ht,mul_lt_mul_of_pos_left (hlocal t ht) hwt⟩

/-- If the weighted activated-slot count never exceeds the weighted
inactive count after doubling, the proposed flat configuration is
impossible for all positive lengths, irrespective of the other cells. -/
theorem no_balanced_flat (F : Finset T) (r a b o c d : T → E)
    (x : E → ℝ) (hx : ∀ e, 1<x e) (w : T → ℝ)
    (hw : ∀ t ∈ F, 0≤w t) (hwpos : ∃ t ∈ F, 0<w t)
    (hbal : ∀ e, (∑ t ∈ F, w t * row r a b o c d t e) ≤ 0) :
    ¬ (∀ t ∈ F,
      rawCos (x (r t)) (x (a t)) (x (b t)) (x (o t)) (x (c t)) (x (d t)) ≤ -1) := by
  intro hf
  have h := weighted_flat_log_gap F r a b o c d x hx w hw hwpos hf
  have hl : 0≤(∑ t ∈ F, w t)*Real.log 4 :=
    mul_nonneg (Finset.sum_nonneg hw) (Real.log_nonneg (by norm_num))
  have hu : (∑ e, (∑ t ∈ F, w t * row r a b o c d t e)*Real.log (x e)) ≤ 0 :=
    Finset.sum_nonpos fun e _ => mul_nonpos_of_nonpos_of_nonneg
      (hbal e) (Real.log_nonneg (hx e).le)
  linarith

/-- A flat activated pair strictly dominates each of its other opposite
pairs, giving two independent linear inequalities in log-cosh. -/
theorem flat_one_cross_log (r a b o c d : ℝ)
    (hr : 1<r) (ha : 1<a) (hb : 1<b) (ho : 1<o) (hc : 1<c) (hd : 1<d)
    (hf : rawCos r a b o c d ≤ -1) :
    Real.log a+Real.log c<Real.log r+Real.log o ∧
      Real.log b+Real.log d<Real.log r+Real.log o := by
  have h := flat_cross_products r a b o c d hr ha hb ho hc hd hf
  have hA : 0<a*c := mul_pos (by linarith) (by linarith)
  have hB : 0<b*d := mul_pos (by linarith) (by linarith)
  have hR : 0<r*o := mul_pos (by linarith) (by linarith)
  have h1 := Real.strictMonoOn_log hA hR (show a*c<r*o by linarith)
  have h2 := Real.strictMonoOn_log hB hR (show b*d<r*o by linarith)
  rw [Real.log_mul (by linarith : a≠0) (by linarith : c≠0),
      Real.log_mul (by linarith : r≠0) (by linarith : o≠0)] at h1
  rw [Real.log_mul (by linarith : b≠0) (by linarith : d≠0),
      Real.log_mul (by linarith : r≠0) (by linarith : o≠0)] at h2
  exact ⟨h1,h2⟩

def pairRow (r o a c : T → E) (t : T) (e : E) : ℝ :=
  (if r t=e then 1 else 0)+(if o t=e then 1 else 0)-
    ((if a t=e then 1 else 0)+(if c t=e then 1 else 0))

theorem pairRow_eval (r o a c : T → E) (t : T) (v : E → ℝ) :
    (∑ e, pairRow r o a c t e * v e)=v (r t)+v (o t)-v (a t)-v (c t) := by
  simp only [pairRow,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  ring

/-- Separate nonnegative certificate weights may be assigned to either
cross-pair inequality at each flat cell. This includes exact product-order
cycles of arbitrary length, even when the equal-weight gap cannot detect them. -/
theorem no_cross_pair_certificate (F : Finset T) (r a b o c d : T → E)
    (x : E → ℝ) (hx : ∀ e, 1<x e) (u v : T → ℝ)
    (hu : ∀ t∈F, 0≤u t) (hv : ∀ t∈F, 0≤v t)
    (hpos : ∃ t∈F, 0<u t ∨ 0<v t)
    (hbal : ∀ e, (∑ t∈F, (u t * pairRow r o a c t e +
        v t * pairRow r o b d t e))≤0) :
    ¬ (∀ t∈F, rawCos (x (r t)) (x (a t)) (x (b t))
       (x (o t)) (x (c t)) (x (d t))≤ -1) := by
  intro hf
  have hlocal (t : T) (ht : t∈F) :
      0<(∑ e, pairRow r o a c t e * Real.log (x e)) ∧
      0<(∑ e, pairRow r o b d t e * Real.log (x e)) := by
    rw [pairRow_eval,pairRow_eval]
    obtain ⟨h1,h2⟩ := flat_one_cross_log _ _ _ _ _ _ (hx _) (hx _) (hx _) (hx _) (hx _) (hx _) (hf t ht)
    constructor <;> linarith
  have hp : 0<∑ t∈F, (u t*(∑ e, pairRow r o a c t e * Real.log (x e))+
      v t*(∑ e, pairRow r o b d t e * Real.log (x e))) := by
    apply Finset.sum_pos'
    · intro t ht
      exact add_nonneg (mul_nonneg (hu t ht) (hlocal t ht).1.le)
        (mul_nonneg (hv t ht) (hlocal t ht).2.le)
    · obtain ⟨t,ht,h⟩ := hpos
      refine ⟨t,ht,?_⟩
      rcases h with h|h
      · exact add_pos_of_pos_of_nonneg (mul_pos h (hlocal t ht).1)
          (mul_nonneg (hv t ht) (hlocal t ht).2.le)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (hu t ht) (hlocal t ht).1.le)
          (mul_pos h (hlocal t ht).2)
  have he : (∑ e, (∑ t∈F, (u t * pairRow r o a c t e +
      v t * pairRow r o b d t e))*Real.log (x e)) =
      ∑ t∈F, (u t*(∑ e, pairRow r o a c t e * Real.log (x e))+
      v t*(∑ e, pairRow r o b d t e * Real.log (x e))) := by
    simp_rw [Finset.sum_mul,add_mul,mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
  rw [← he] at hp
  have hn : (∑ e, (∑ t∈F, (u t * pairRow r o a c t e +
      v t * pairRow r o b d t e))*Real.log (x e))≤0 :=
    Finset.sum_nonpos fun e _ => mul_nonpos_of_nonpos_of_nonneg
      (hbal e) (Real.log_nonneg (hx e).le)
  linarith

/-- Algebraic sufficient condition for a prescribed packet to be flat:
the dominant active triple beats each positive numerator term by ten,
and each determinant factor is at most three times its cubic term. -/
theorem power_dominance_flat (r a b o c d : ℝ)
    (hr : 1<r) (ha : 1<a) (hb : 1<b) (ho : 1<o) (hc : 1<c) (hd : 1<d)
    (h1 : 10*a*b≤r^2*o) (h2 : 10*c*d≤r^2*o) (h3 : 10*o≤r^2*o)
    (h4 : 10*a*c≤r*o) (h5 : 10*b*d≤r*o)
    (h6 : D1 r a d≤3*r*a*d) (h7 : D2 r b c≤3*r*b*c) :
    rawCos r a b o c d < -1 := by
  obtain ⟨⟨hp,hq⟩,_⟩ := original_cosine_interface r a b o c d hr ha hb ho hc hd
  have hx : 0<r^2*o := mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  have hn : N r a b o c d≤ -(r^2*o)/2 := by
    have h4' := mul_le_mul_of_nonneg_left h4 (show 0≤r by linarith)
    have h5' := mul_le_mul_of_nonneg_left h5 (show 0≤r by linarith)
    unfold N
    nlinarith only [h1,h2,h3,h4',h5']
  have hab : (10*a*c)*(10*b*d)≤(r*o)*(r*o) :=
    mul_le_mul h4 h5 (by positivity) (by positivity)
  have hD := mul_le_mul h6 h7 hq.le (show 0≤3*r*a*d by positivity)
  have hD' : D1 r a d*D2 r b c ≤ (9/100)*(r^2*o)^2 := by
    have hab' := mul_le_mul_of_nonneg_left hab (show 0≤r^2 by positivity)
    nlinarith only [hD,hab']
  have hroot : Real.sqrt (D1 r a d*D2 r b c) < (r^2*o)/2 := by
    apply (Real.sqrt_lt' (by positivity : 0<r^2*o/2)).2
    nlinarith only [hD',sq_pos_of_pos hx]
  unfold rawCos
  apply (div_lt_iff₀ (Real.sqrt_pos.mpr (mul_pos hp hq))).2
  linarith only [hn,hroot]

/-- Explicit decade power construction. The two strict integer opposite
pair inequalities suffice once every exponent lies in the common-shift
window [2D+1,3D+1]. No transcendental root search is needed. -/
theorem decade_power_flat (D R A B O C J : ℕ)
    (hl : 2*D+1≤R ∧ 2*D+1≤A ∧ 2*D+1≤B ∧ 2*D+1≤O ∧ 2*D+1≤C ∧ 2*D+1≤J)
    (hu : R≤3*D+1 ∧ A≤3*D+1 ∧ B≤3*D+1 ∧ O≤3*D+1 ∧ C≤3*D+1 ∧ J≤3*D+1)
    (hAC : A+C<R+O) (hBJ : B+J<R+O) :
    rawCos ((10:ℝ)^R) (10^A) (10^B) (10^O) (10^C) (10^J) < -1 := by
  rcases hl with ⟨lR,lA,lB,lO,lC,lJ⟩
  rcases hu with ⟨uR,uA,uB,uO,uC,uJ⟩
  have hp (m n : ℕ) (h : m≤n) : (10:ℝ)^m≤10^n :=
    pow_le_pow_right₀ (by norm_num) h
  have hpos (n : ℕ) (h : 1≤n) : 1<(10:ℝ)^n := by
    have hh := hp 1 n h
    norm_num at hh
    linarith
  have h10 (m n : ℕ) (h : m<n) : (10:ℝ)*10^m≤10^n := by
    rw [← pow_succ']
    exact hp _ _ (by omega)
  have h1 : (10:ℝ)*10^A*10^B≤(10^R)^2*10^O := by
    rw [mul_assoc,← pow_add,← pow_mul,← pow_add]
    exact h10 _ _ (by omega)
  have h2 : (10:ℝ)*10^C*10^J≤(10^R)^2*10^O := by
    rw [mul_assoc,← pow_add,← pow_mul,← pow_add]
    exact h10 _ _ (by omega)
  have h3 : (10:ℝ)*10^O≤(10^R)^2*10^O := by
    rw [← pow_mul,← pow_add]
    exact h10 _ _ (by omega)
  have h4 : (10:ℝ)*10^A*10^C≤10^R*10^O := by
    rw [mul_assoc,← pow_add,← pow_add]
    exact h10 _ _ hAC
  have h5 : (10:ℝ)*10^B*10^J≤10^R*10^O := by
    rw [mul_assoc,← pow_add,← pow_add]
    exact h10 _ _ hBJ
  have det (i j k : ℕ) (li : 2*D+1≤ i) (lj : 2*D+1≤ j) (lk : 2*D+1≤ k)
      (ui : i≤3*D+1) (uj : j≤3*D+1) (uk : k≤3*D+1) :
      D1 ((10:ℝ)^i) (10^j) (10^k)≤3*10^i*10^j*10^k := by
    have hi := h10 (i*2) (i+j+k) (by omega)
    have hj := h10 (j*2) (i+j+k) (by omega)
    have hk := h10 (k*2) (i+j+k) (by omega)
    rw [pow_mul,pow_add,pow_add] at hi hj hk
    unfold D1
    nlinarith only [hi,hj,hk]
  apply power_dominance_flat _ _ _ _ _ _ (hpos R (by omega)) (hpos A (by omega))
    (hpos B (by omega)) (hpos O (by omega)) (hpos C (by omega)) (hpos J (by omega))
    h1 h2 h3 h4 h5 (det R A J lR lA lJ uR uA uJ)
  simpa only [D1,D2] using det R B C lR lB lC uR uB uC


end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPFlatLogCertificate
