/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact determinant cube cancellation, conditional sum and integral phase rigidity for actual triangular overlap matrices. -/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

set_option autoImplicit false
open scoped BigOperators
open Matrix Unitary
noncomputable section

namespace D5.S3.Quantum.Measurement.HigherUnbiased.ThreefoldDeterminantCore

variable {n r d : ℕ}

/-- The positive and negative vertices of an oriented outcome cube. -/
def cubePos (t : Fin n → Fin n → Fin n → ℤ)
    (a b c a' b' c' : Fin n) : ℤ :=
  t a b c + t a' b' c + t a' b c' + t a b' c'

def cubeNeg (t : Fin n → Fin n → Fin n → ℤ)
    (a b c a' b' c' : Fin n) : ℤ :=
  t a' b c + t a b' c + t a b c' + t a' b' c'

def cubeDiff (t : Fin n → Fin n → Fin n → ℤ)
    (a b c a' b' c' : Fin n) : ℤ :=
  cubePos t a b c a' b' c' - cubeNeg t a b c a' b' c'

/-- The actual product of the three normalized edge matrices. -/
def triangle (U S W : Fin n → Fin n → Matrix (Fin r) (Fin r) ℂ)
    (a b c : Fin n) : Matrix (Fin r) (Fin r) ℂ :=
  U a b * S b c * W c a

theorem det_triangle (U S W : Fin n → Fin n → Matrix (Fin r) (Fin r) ℂ)
    (a b c : Fin n) :
    (triangle U S W a b c).det = (U a b).det * (S b c).det * (W c a).det := by
  simp [triangle, Matrix.det_mul]

/-- Actual determinants on the opposite cube vertices cancel exactly:
each edge factor occurs twice on opposite sides. -/
theorem determinant_cube_identity
    (U S W : Fin n → Fin n → Matrix (Fin r) (Fin r) ℂ)
    (a b c a' b' c' : Fin n) :
    (triangle U S W a b c).det * (triangle U S W a' b' c).det *
      (triangle U S W a' b c').det * (triangle U S W a b' c').det =
    (triangle U S W a' b c).det * (triangle U S W a b' c).det *
      (triangle U S W a b c').det * (triangle U S W a' b' c').det := by
  simp only [det_triangle]
  ring

/-- Exact phases of the actual determinants force the alternating exponent
to be a root of unity. -/
theorem determinant_cube_zpow
    (U S W : Fin n → Fin n → Matrix (Fin r) (Fin r) ℂ)
    (t : Fin n → Fin n → Fin n → ℤ) (z : ℂ) (hz : z ≠ 0)
    (hdet : ∀ a b c, (triangle U S W a b c).det = z ^ t a b c)
    (a b c a' b' c' : Fin n) :
    z ^ cubeDiff t a b c a' b' c' = 1 := by
  have he := determinant_cube_identity U S W a b c a' b' c'
  simp only [hdet, ← zpow_add₀ hz] at he
  unfold cubeDiff cubePos cubeNeg
  rw [zpow_sub₀ hz, he, div_self (zpow_ne_zero _ hz)]

/-- Every centered array averages its cube difference to n³ times the
unprimed entry. This sums all primed outcomes, including coincident ones. -/
theorem centered_cube_sum (t : Fin n → Fin n → Fin n → ℤ)
    (ha : ∀ b c, ∑ a, t a b c = 0)
    (hb : ∀ a c, ∑ b, t a b c = 0)
    (hc : ∀ a b, ∑ c, t a b c = 0)
    (a b c : Fin n) :
    (∑ a', ∑ b', ∑ c', cubeDiff t a b c a' b' c') = (n : ℤ)^3 * t a b c := by
  unfold cubeDiff cubePos cubeNeg
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [hc,Finset.sum_const]
  simp only [nsmul_eq_mul]
  simp only [← Finset.mul_sum,hb,ha,mul_zero,Finset.sum_const_zero,Finset.card_univ,Fintype.card_fin]
  ring

theorem centered_cube_zero (t : Fin n → Fin n → Fin n → ℤ)
    (hn : 0 < n)
    (ha : ∀ b c, ∑ a, t a b c = 0)
    (hb : ∀ a c, ∑ b, t a b c = 0)
    (hc : ∀ a b, ∑ c, t a b c = 0)
    (hdelta : ∀ a b c a' b' c', cubeDiff t a b c a' b' c' = 0) :
    ∀ a b c, t a b c = 0 := by
  intro a b c
  have h := centered_cube_sum t ha hb hc a b c
  simp only [hdelta,Finset.sum_const_zero] at h
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hn')

/-- The n=4 order-six modular branch, before extracting rank parity. -/
theorem centered_cube_mod_six (t : Fin 4 → Fin 4 → Fin 4 → ℤ)
    (ha : ∀ b c, ∑ a, t a b c = 0)
    (hb : ∀ a c, ∑ b, t a b c = 0)
    (hc : ∀ a b, ∑ c, t a b c = 0)
    (hdelta : ∀ a b c a' b' c', (6 : ℤ) ∣ cubeDiff t a b c a' b' c') :
    ∀ a b c, (3 : ℤ) ∣ t a b c := by
  intro a b c
  have hd : (6:ℤ) ∣ ∑ a', ∑ b', ∑ c', cubeDiff t a b c a' b' c' := by
    apply Finset.dvd_sum
    intro a' _
    apply Finset.dvd_sum
    intro b' _
    apply Finset.dvd_sum
    intro c' _
    exact hdelta a b c a' b' c'
  rw [centered_cube_sum t ha hb hc] at hd
  norm_num at hd
  omega

/-- A nonzero integer power equal to one makes both z and its inverse
integral, via actual positive powers. -/
theorem integral_phase_pair (z : ℂ) (_h0 : z ≠ 0) (k : ℤ) (hk : k ≠ 0)
    (h : z ^ k = 1) : IsIntegral ℤ z ∧ IsIntegral ℤ z⁻¹ := by
  have hk' : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  have hp : z ^ k.natAbs = 1 := by
    cases k with
    | ofNat m => simpa using h
    | negSucc m =>
      change (z ^ (m+1 : ℕ))⁻¹=1 at h
      exact inv_eq_one.mp h
  have hpi : z⁻¹ ^ k.natAbs = 1 := by rw [inv_pow,hp,inv_one]
  constructor
  · apply IsIntegral.of_pow hk'
    rw [hp]
    exact isIntegral_one
  · apply IsIntegral.of_pow hk'
    rw [hpi]
    exact isIntegral_one

/-- The actual phase equation (z+z⁻¹)²=4/n has no finite-order solution
when n≥5: a rational algebraic integer strictly between zero and one
cannot exist. -/
theorem large_phase_infinite (n : ℕ) (hn : 5 ≤ n) (z : ℂ)
    (hz : z ≠ 0) (hphase : (z+z⁻¹)^2 = ((4:ℚ)/n : ℚ)) :
    ∀ k : ℤ, z^k = 1 → k = 0 := by
  intro k hk
  by_contra hk0
  obtain ⟨hi,hii⟩ := integral_phase_pair z hz k hk0 hk
  have hund : IsIntegral ℤ ((4 : ℚ)/n : ℚ) := by
    apply (isIntegral_ratCast_iff (K := ℂ)).mp
    rw [←hphase]
    exact (hi.add hii).pow 2
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hund
  have hnp : (0:ℚ) < n := by exact_mod_cast (show 0<n by omega)
  have hn5 : (5:ℚ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℚ)<4/n := by positivity
  have hlt : (4:ℚ)/n<1 := by apply (div_lt_iff₀ hnp).2; linarith
  change (m:ℚ)=4/n at hm
  have hm0 : (0:ℤ)<m := by exact_mod_cast (hm ▸ hp)
  have hm1 : m<(1:ℤ) := by exact_mod_cast (hm ▸ hlt)
  omega

theorem actual_large_phase_balance
    (U S W : Fin n → Fin n → Matrix (Fin r) (Fin r) ℂ)
    (t : Fin n → Fin n → Fin n → ℤ)
    (hn : 5≤n) (z : ℂ) (hz : z≠0)
    (hphase : (z+z⁻¹)^2 = ((4:ℚ)/n : ℚ))
    (hdet : ∀ a b c, (triangle U S W a b c).det = z ^ t a b c)
    (ha : ∀ b c, ∑ a, t a b c = 0)
    (hb : ∀ a c, ∑ b, t a b c = 0)
    (hc : ∀ a b, ∑ c, t a b c = 0) :
    ∀ a b c, t a b c=0 := by
  apply centered_cube_zero t (by omega) ha hb hc
  intro a b c a' b' c'
  exact large_phase_infinite n hn z hz hphase _ (determinant_cube_zpow U S W t z hz hdet a b c a' b' c')


/-- Scalar normalized overlap of actual rectangular outcome isometries. -/
def edge (s : ℂ) (A B : Fin n → Matrix (Fin d) (Fin r) ℂ) :
    Fin n → Fin n → Matrix (Fin r) (Fin r) ℂ :=
  fun a b => s • ((A a)ᴴ * B b)

/-- Completeness of the middle outcome system collapses the actual
rectangular triangular matrix words in the chosen anchor fibre. -/
theorem sum_triangle_middle
    (s : ℂ) (A B C : Fin n → Matrix (Fin d) (Fin r) ℂ)
    (hB : ∑ b, B b * (B b)ᴴ = 1)
    (a c : Fin n) :
    (∑ b, triangle (edge s A B) (edge s B C) (edge s C A) a b c) =
      s^3 • ((A a)ᴴ * C c * (C c)ᴴ * A a) := by
  unfold triangle edge
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
  have hassoc (b:Fin n) :
      (A a)ᴴ * B b * ((B b)ᴴ * C c) * ((C c)ᴴ * A a) =
      (A a)ᴴ * (B b*(B b)ᴴ) * C c * (C c)ᴴ * A a := by
    simp only [Matrix.mul_assoc]
  simp_rw [hassoc]
  rw [←Finset.smul_sum]
  rw [←Matrix.sum_mul,←Matrix.sum_mul,←Matrix.sum_mul,←Matrix.mul_sum,hB,Matrix.mul_one]
  congr 1
  ring

/-- The actual pair unbiased compression provides the scalar middle sum,
with the root normalization algebraically explicit. -/
theorem sum_triangle_middle_unbiased
    (s : ℂ) (A B C : Fin n → Matrix (Fin d) (Fin r) ℂ)
    (hB : ∑ b, B b * (B b)ᴴ = 1)
    (a c : Fin n)
    (hcomp : (A a)ᴴ * C c * (C c)ᴴ * A a = (s⁻¹)^2 • (1 : Matrix (Fin r) (Fin r) ℂ))
    (hs:s≠0) :
    (∑ b, triangle (edge s A B) (edge s B C) (edge s C A) a b c)
      = s • (1 : Matrix (Fin r) (Fin r) ℂ) := by
  rw [sum_triangle_middle s A B C hB a c,hcomp,smul_smul]
  congr 1
  field_simp

theorem triangle_trace_cycle
    (U S W : Fin n → Fin n → Matrix (Fin r) (Fin r) ℂ) (a b c : Fin n) :
    (triangle U S W a b c).trace = (triangle S W U b c a).trace := by
  unfold triangle
  rw [Matrix.mul_assoc]
  exact Matrix.trace_mul_comm _ _

/-- The normalized triangle traces have scalar conditional sums in all
three outcome directions, after rotating the changed anchor cyclically. -/
theorem actual_triangle_trace_lines
    (s : ℂ) (A B C : Fin n → Matrix (Fin d) (Fin r) ℂ)
    (hA : ∑ a, A a * (A a)ᴴ = 1)
    (hB : ∑ b, B b * (B b)ᴴ = 1)
    (hC : ∑ c, C c * (C c)ᴴ = 1)
    (hs:s≠0)
    (hAC : ∀ a c, (A a)ᴴ * C c * (C c)ᴴ * A a = (s⁻¹)^2 • (1 : Matrix (Fin r) (Fin r) ℂ))
    (hBA : ∀ b a, (B b)ᴴ * A a * (A a)ᴴ * B b = (s⁻¹)^2 • (1 : Matrix (Fin r) (Fin r) ℂ))
    (hCB : ∀ c b, (C c)ᴴ * B b * (B b)ᴴ * C c = (s⁻¹)^2 • (1 : Matrix (Fin r) (Fin r) ℂ)) :
    (∀ b c, ∑ a, (triangle (edge s A B) (edge s B C) (edge s C A) a b c).trace = s*r) ∧
    (∀ a c, ∑ b, (triangle (edge s A B) (edge s B C) (edge s C A) a b c).trace = s*r) ∧
    (∀ a b, ∑ c, (triangle (edge s A B) (edge s B C) (edge s C A) a b c).trace = s*r) := by
  constructor
  · intro b c
    simp_rw [triangle_trace_cycle (edge s A B) (edge s B C) (edge s C A),
      triangle_trace_cycle (edge s B C) (edge s C A) (edge s A B)]
    rw [←Matrix.trace_sum,sum_triangle_middle_unbiased s C A B hA c b (hCB c b) hs]
    simp [Matrix.trace_smul,smul_eq_mul]
  constructor
  · intro a c
    rw [←Matrix.trace_sum,sum_triangle_middle_unbiased s A B C hB a c (hAC a c) hs]
    simp [Matrix.trace_smul,smul_eq_mul]
  · intro a b
    simp_rw [triangle_trace_cycle (edge s A B) (edge s B C) (edge s C A)]
    rw [←Matrix.trace_sum,sum_triangle_middle_unbiased s B C A hC b a (hBA b a) hs]
    simp [Matrix.trace_smul,smul_eq_mul]

/-- A literal imaginary trace formula and all three scalar trace lines
give centered integer multiplicities when the imaginary scale is nonzero. -/
theorem centered_imbalance_of_trace_lines
    (U S W : Fin n → Fin n → Matrix (Fin r) (Fin r) ℂ)
    (t : Fin n → Fin n → Fin n → ℤ) (v s : ℝ) (hv : v≠0)
    (him : ∀ a b c, (triangle U S W a b c).trace.im=v*(t a b c:ℝ))
    (ha : ∀ b c, ∑ a, (triangle U S W a b c).trace = (s:ℂ)*r)
    (hb : ∀ a c, ∑ b, (triangle U S W a b c).trace = (s:ℂ)*r)
    (hc : ∀ a b, ∑ c, (triangle U S W a b c).trace = (s:ℂ)*r) :
    (∀ b c, ∑ a,t a b c=0) ∧ (∀ a c, ∑ b,t a b c=0) ∧
      (∀ a b, ∑ c,t a b c=0) := by
  have cancel (f : Fin n → ℤ) (h : ∑ a, v*(f a:ℝ)=0) : ∑ a,f a=0 := by
    rw [←Finset.mul_sum] at h
    exact_mod_cast (mul_eq_zero.mp h).resolve_left hv
  constructor
  · intro b c
    apply cancel
    have h := congrArg Complex.im (ha b c)
    simpa [map_sum,him,Complex.mul_im] using h
  constructor
  · intro a c
    apply cancel
    have h := congrArg Complex.im (hb a c)
    simpa [map_sum,him,Complex.mul_im] using h
  · intro a b
    apply cancel
    have h := congrArg Complex.im (hc a b)
    simpa [map_sum,him,Complex.mul_im] using h


/-- The actual normalized holonomy expressed as its Hermitian involution. -/
def fromInvolution (u v : ℝ) (H : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  (u:ℂ) • 1 + ((v:ℂ)*Complex.I) • H

theorem hermitian_involution_eigenvalue
    (H : Matrix (Fin r) (Fin r) ℂ) (hh : H.IsHermitian)
    (h2 : H*H=1) (i : Fin r) :
    hh.eigenvalues i=1 ∨ hh.eigenvalues i = -1 := by
  let f := conjStarAlgAut ℂ _ (star hh.eigenvectorUnitary)
  have he : f H = Matrix.diagonal (RCLike.ofReal ∘ hh.eigenvalues) :=
    hh.conjStarAlgAut_star_eigenvectorUnitary
  have hp := congrArg f h2
  rw [map_mul, map_one,he,Matrix.diagonal_mul_diagonal] at hp
  have hi := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ => M i i) hp
  have hi' : (hh.eigenvalues i : ℂ)*(hh.eigenvalues i : ℂ)=1 := by
    simpa using hi
  have hr : (hh.eigenvalues i)^2=1 := by
    exact_mod_cast (show ((hh.eigenvalues i:ℂ))^2=1 by simpa [pow_two] using hi')
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hr.trans (by norm_num : (1:ℝ)^2=1).symm) with h|h
  · exact Or.inl h
  · exact Or.inr h

def positiveMultiplicity {H : Matrix (Fin r) (Fin r) ℂ} (hh : H.IsHermitian) : ℕ :=
  (Finset.univ.filter (fun i => hh.eigenvalues i=1)).card

def spectralImbalance {H : Matrix (Fin r) (Fin r) ℂ} (hh : H.IsHermitian) : ℤ :=
  2*(positiveMultiplicity hh:ℤ) - r

theorem involution_imbalance_even
    {H : Matrix (Fin r) (Fin r) ℂ} (hh : H.IsHermitian)
    (hz : spectralImbalance hh=0) : Even r := by
  unfold spectralImbalance at hz
  refine ⟨positiveMultiplicity hh,?_⟩
  omega

/-- The normalized holonomy is diagonalized by the actual Hermitian
eigenvector unitary. -/
theorem involution_diagonalized
    (u v : ℝ) (H : Matrix (Fin r) (Fin r) ℂ) (hh : H.IsHermitian) :
    conjStarAlgAut ℂ _ (star hh.eigenvectorUnitary) (fromInvolution u v H) =
      Matrix.diagonal (fun i => (u:ℂ)+(v:ℂ)*Complex.I*(hh.eigenvalues i:ℂ)) := by
  unfold fromInvolution
  rw [map_add, map_smul, map_one, map_smul, hh.conjStarAlgAut_star_eigenvectorUnitary]
  ext i j
  by_cases h : i=j
  · subst j
    simp [Matrix.smul_apply,smul_eq_mul]
  · simp [Matrix.smul_apply,h,smul_eq_mul]

def signedEigenvalue {H : Matrix (Fin r) (Fin r) ℂ} (hh : H.IsHermitian)
    (i:Fin r) : ℤ := if hh.eigenvalues i=1 then 1 else -1

theorem signedEigenvalue_sum
    {H : Matrix (Fin r) (Fin r) ℂ} (hh : H.IsHermitian) :
    (∑ i, signedEigenvalue hh i)=spectralImbalance hh := by
  unfold signedEigenvalue spectralImbalance positiveMultiplicity
  rw [Finset.sum_ite]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,mul_neg_one]
  have hc := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin r))) (fun i => hh.eigenvalues i=1)
  rw [Finset.card_univ,Fintype.card_fin] at hc
  omega

theorem eigenvalue_eq_signed
    (H : Matrix (Fin r) (Fin r) ℂ) (hh : H.IsHermitian)
    (h2 : H*H=1) (i:Fin r) :
    hh.eigenvalues i=(signedEigenvalue hh i:ℝ) := by
  rcases hermitian_involution_eigenvalue H hh h2 i with hi|hi
  · simp [hi,signedEigenvalue]
  · simp [hi,signedEigenvalue]

theorem triangle_trace_of_involution
    (u v : ℝ) (H : Matrix (Fin r) (Fin r) ℂ) (hh : H.IsHermitian)
    (h2 : H*H=1) :
    (fromInvolution u v H).trace.im = v*(spectralImbalance hh:ℝ) := by
  have htrace := hh.trace_eq_sum_eigenvalues
  have hsum : (∑ i, hh.eigenvalues i) = (spectralImbalance hh:ℝ) := by
    calc
      _ = ∑ i, (signedEigenvalue hh i:ℝ) := Finset.sum_congr rfl
        (fun i _ => eigenvalue_eq_signed H hh h2 i)
      _ = _ := by rw [←Int.cast_sum,signedEigenvalue_sum]
  have hsumC : (∑ i, (hh.eigenvalues i:ℂ))=(spectralImbalance hh:ℂ) := by exact_mod_cast hsum
  have ht : H.trace=(spectralImbalance hh:ℂ) := htrace.trans hsumC
  unfold fromInvolution
  rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,ht]
  simp [Matrix.trace_one,smul_eq_mul,Complex.mul_im,Complex.mul_re]

private theorem prod_zpow_sum (s : Finset (Fin r)) (a : Fin r → ℤ)
    (z:ℂ) (hz:z≠0) : ∏ i∈s,z^a i = z^(∑ i∈s,a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add₀ hz]

theorem triangle_det_of_involution
    (u v : ℝ) (H : Matrix (Fin r) (Fin r) ℂ) (hh : H.IsHermitian)
    (h2 : H*H=1) (hz : ((u:ℂ)+(v:ℂ)*Complex.I)≠0)
    (hunit: u^2+v^2=1) :
    (fromInvolution u v H).det =
      ((u:ℂ)+(v:ℂ)*Complex.I)^spectralImbalance hh := by
  let z : ℂ := (u:ℂ)+(v:ℂ)*Complex.I
  have hzinv : z⁻¹=(u:ℂ)-(v:ℂ)*Complex.I := by
    apply inv_eq_of_mul_eq_one_right
    dsimp [z]
    have hc : (u:ℂ)^2+(v:ℂ)^2=1 := by exact_mod_cast hunit
    linear_combination hc - (v:ℂ)^2*Complex.I_sq
  have hd := involution_diagonalized u v H hh
  have hdet := congrArg Matrix.det hd
  rw [conjStarAlgAut_apply,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal] at hdet
  have hU : ((hh.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)ᴴ *
        hh.eigenvectorUnitary).det=1 := by
    change (star (hh.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ) *
      (hh.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)).det=1
    rw [Unitary.coe_star_mul_self]
    exact Matrix.det_one
  have hU' : (star (hh.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)).det *
        (hh.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ).det=1 := by
    rw [←Matrix.det_mul]
    exact hU
  simp only [Unitary.coe_star,star_star] at hdet
  rw [mul_right_comm, hU',one_mul] at hdet
  change _ = z^spectralImbalance hh
  rw [hdet]
  calc
    _ = ∏ i, z^signedEigenvalue hh i := by
      apply Finset.prod_congr rfl
      intro i _
      rcases hermitian_involution_eigenvalue H hh h2 i with hi|hi
      · simp [hi,signedEigenvalue,z]
      · norm_num [hi,signedEigenvalue,z,hzinv]
        ring
    _ = _ := by rw [prod_zpow_sum Finset.univ _ z hz,signedEigenvalue_sum]




/-- Literal inverse of the normalized complex triangle. -/
def involutionOfTriangle (u v : ℝ) (Z : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  (((v:ℂ)*Complex.I)⁻¹) • (Z-(u:ℂ) • 1)

theorem from_involution_of_triangle (u v : ℝ) (Z : Matrix (Fin r) (Fin r) ℂ)
    (hv:v≠0) :
    fromInvolution u v (involutionOfTriangle u v Z)=Z := by
  have hvC : (v:ℂ)≠0 := by exact_mod_cast hv
  have hvI : (v:ℂ)*Complex.I≠0 := mul_ne_zero hvC Complex.I_ne_zero
  unfold fromInvolution involutionOfTriangle
  rw [smul_smul,mul_inv_cancel₀ hvI,one_smul]
  abel

theorem actual_triangle_hermitian (u v : ℝ) (Z : Matrix (Fin r) (Fin r) ℂ)
    (hpart : Z+Zᴴ=(2*(u:ℂ)) • (1:Matrix (Fin r) (Fin r) ℂ)) :
    (involutionOfTriangle u v Z).IsHermitian := by
  have hz : Zᴴ = (2*(u:ℂ)) • (1:Matrix (Fin r) (Fin r) ℂ)-Z := by
    rw [←hpart]
    abel
  unfold Matrix.IsHermitian involutionOfTriangle
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one,hz]
  simp [star_mul',star_inv₀,Complex.conj_ofReal,Complex.conj_I]
  module

theorem actual_triangle_involution (u v : ℝ) (Z : Matrix (Fin r) (Fin r) ℂ)
    (hv:v≠0) (huv:u^2+v^2=1)
    (hpart : Z+Zᴴ=(2*(u:ℂ)) • (1:Matrix (Fin r) (Fin r) ℂ))
    (hunit : Zᴴ*Z=1) :
    involutionOfTriangle u v Z * involutionOfTriangle u v Z=1 := by
  have hz : Zᴴ = (2*(u:ℂ)) • (1:Matrix (Fin r) (Fin r) ℂ)-Z := by
    rw [←hpart]
    abel
  have hZZ : Z*Z=(2*(u:ℂ)) • Z-1 := by
    rw [hz,sub_mul,smul_mul_assoc,one_mul] at hunit
    rw [←hunit]
    abel
  have hc : (u:ℂ)^2+(v:ℂ)^2=1 := by exact_mod_cast huv
  have hJ : (Z-(u:ℂ) • 1)*(Z-(u:ℂ) • 1)=-(v:ℂ)^2 • (1:Matrix (Fin r) (Fin r) ℂ) := by
    calc
      _ = ((u:ℂ)^2-1) • (1:Matrix (Fin r) (Fin r) ℂ) := by
        simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,hZZ]
        module
      _ = _ := by
        have hw : (u:ℂ)^2-1=-(v:ℂ)^2 := by linear_combination hc
        rw [hw]
  unfold involutionOfTriangle
  simp only [smul_mul_assoc,mul_smul_comm,hJ,smul_smul]
  have hvC : (v:ℂ)≠0 := by exact_mod_cast hv
  have h : (((v:ℂ)*Complex.I)⁻¹) * (((v:ℂ)*Complex.I)⁻¹) * (-(v:ℂ)^2)=1 := by
    field_simp
    rw [Complex.I_sq]
  rw [←mul_assoc,h,one_smul]



/-- Actual normalized phase of a two-eigenvalue triangle. -/
theorem actual_phase_equation (n : ℕ) (u v : ℝ)
    (hu : u^2 = 1/(n:ℝ)) (huv : u^2+v^2=1) :
    ((u:ℂ)+(v:ℂ)*Complex.I+((u:ℂ)+(v:ℂ)*Complex.I)⁻¹)^2 =
      ((4:ℚ)/n:ℚ) := by
  have huc : (u:ℂ)^2=1/(n:ℂ) := by
    have h := congrArg (fun x:ℝ => (x:ℂ)) hu
    push_cast at h
    exact h
  have hc : (u:ℂ)^2+(v:ℂ)^2=1 := by exact_mod_cast huv
  have hi : ((u:ℂ)+(v:ℂ)*Complex.I)⁻¹ = (u:ℂ)-(v:ℂ)*Complex.I := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination hc-(v:ℂ)^2*Complex.I_sq
  rw [hi]
  push_cast
  linear_combination 4*huc

/-- The normalized triangle of actual complete outcome isometries has
balanced multiplicities, unit determinant and even common rank for n≥5.
The hypotheses are literal matrix forms of pair compression and the
unitary, scalar-Hermitian-part triangle relations. -/
theorem actual_threefold_even_rank
    (hn : 5≤n) (s u v : ℝ) (hs:s≠0) (hv:v≠0)
    (hu:u^2=1/(n:ℝ)) (huv:u^2+v^2=1)
    (A B C : Fin n → Matrix (Fin d) (Fin r) ℂ)
    (hA : ∑ a, A a * (A a)ᴴ=1)
    (hB : ∑ b, B b * (B b)ᴴ=1)
    (hC : ∑ c, C c * (C c)ᴴ=1)
    (hAC : ∀ a c, (A a)ᴴ*C c*(C c)ᴴ*A a= ((s:ℂ)⁻¹)^2 • (1:Matrix (Fin r) (Fin r) ℂ))
    (hBA : ∀ b a, (B b)ᴴ*A a*(A a)ᴴ*B b= ((s:ℂ)⁻¹)^2 • (1:Matrix (Fin r) (Fin r) ℂ))
    (hCB : ∀ c b, (C c)ᴴ*B b*(B b)ᴴ*C c= ((s:ℂ)⁻¹)^2 • (1:Matrix (Fin r) (Fin r) ℂ))
    (hpart : ∀ a b c,
      triangle (edge (s:ℂ) A B) (edge (s:ℂ) B C) (edge (s:ℂ) C A) a b c +
      (triangle (edge (s:ℂ) A B) (edge (s:ℂ) B C) (edge (s:ℂ) C A) a b c)ᴴ =
      (2*(u:ℂ)) • (1:Matrix (Fin r) (Fin r) ℂ))
    (hunit : ∀ a b c,
      (triangle (edge (s:ℂ) A B) (edge (s:ℂ) B C) (edge (s:ℂ) C A) a b c)ᴴ *
      triangle (edge (s:ℂ) A B) (edge (s:ℂ) B C) (edge (s:ℂ) C A) a b c=1) :
    Even r ∧ ∀ a b c,
      (triangle (edge (s:ℂ) A B) (edge (s:ℂ) B C) (edge (s:ℂ) C A) a b c).det=1 ∧
      (triangle (edge (s:ℂ) A B) (edge (s:ℂ) B C) (edge (s:ℂ) C A) a b c).trace.im=0 := by
  let U := edge (s:ℂ) A B
  let S := edge (s:ℂ) B C
  let W := edge (s:ℂ) C A
  let H := fun a b c => involutionOfTriangle u v (triangle U S W a b c)
  have hh (a b c:Fin n) : (H a b c).IsHermitian :=
    actual_triangle_hermitian u v _ (hpart a b c)
  have h2 (a b c:Fin n) : H a b c*H a b c=1 :=
    actual_triangle_involution u v _ hv huv (hpart a b c) (hunit a b c)
  let t := fun a b c => spectralImbalance (hh a b c)
  let z : ℂ := (u:ℂ)+(v:ℂ)*Complex.I
  have hz : z≠0 := by
    intro h
    have h' := congrArg Complex.im h
    simp [z,Complex.mul_im] at h'
    exact hv h'
  have hef (a b c:Fin n) : fromInvolution u v (H a b c)=triangle U S W a b c :=
    from_involution_of_triangle u v _ hv
  have hdet (a b c:Fin n) : (triangle U S W a b c).det=z^t a b c := by
    rw [←hef]
    exact triangle_det_of_involution u v _ _ (h2 a b c) hz huv
  have him (a b c:Fin n) : (triangle U S W a b c).trace.im=v*(t a b c:ℝ) := by
    rw [←hef]
    exact triangle_trace_of_involution u v _ _ (h2 a b c)
  have hsC : (s:ℂ)≠0 := by exact_mod_cast hs
  obtain ⟨ha,hb,hc⟩ := actual_triangle_trace_lines (s:ℂ) A B C hA hB hC hsC hAC hBA hCB
  obtain ⟨hta,htb,htc⟩ := centered_imbalance_of_trace_lines U S W t v s hv him ha hb hc
  have ht := actual_large_phase_balance U S W t hn z hz (actual_phase_equation n u v hu huv)
    hdet hta htb htc
  let a0:Fin n := ⟨0,by omega⟩
  refine ⟨involution_imbalance_even (hh a0 a0 a0) (ht a0 a0 a0),?_⟩
  intro a b c
  change (triangle U S W a b c).det=1 ∧ (triangle U S W a b c).trace.im=0
  rw [hdet,him,ht]
  simp



/-- The actual four-outcome phase. -/
def fourPhase : ℂ := 1/2 + ((Real.sqrt 3:ℝ):ℂ)/2*Complex.I

theorem fourPhase_cube : fourPhase^3 = -1 := by
  have hsq : ((Real.sqrt 3:ℝ):ℂ)^2=3 := by
    exact_mod_cast (Real.sq_sqrt (show 0<=(3:ℝ) by norm_num))
  unfold fourPhase
  let q : ℂ := (Real.sqrt 3:ℝ)
  change (1/2+q/2*Complex.I)^3= -1
  change q^2=3 at hsq
  linear_combination ((3*q^2+q^3*Complex.I)/8)*Complex.I_sq -
    ((3+q*Complex.I)/8)*hsq

theorem fourPhase_sq_ne_one : fourPhase^2≠1 := by
  intro h
  have hi := congrArg Complex.im h
  unfold fourPhase at hi
  simp [pow_two,Complex.mul_im,Complex.mul_re,Complex.add_im,Complex.add_re] at hi
  have hp : 0<Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  nlinarith

theorem fourPhase_order_six : orderOf fourPhase=6 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
  · rw [show (6:ℕ)=3*2 by norm_num,pow_mul,fourPhase_cube]
    norm_num
  · intro p hp hd
    have hp2 : p=2 ∨ p=3 := by
      have hl := Nat.le_of_dvd (by norm_num : 0<6) hd
      interval_cases p <;> norm_num at *
    rcases hp2 with rfl|rfl
    · norm_num [fourPhase_cube]
    · exact fourPhase_sq_ne_one

/-- Unit-circle zpow at the actual order-six phase forces 6 to divide
the integer exponent. -/
theorem fourPhase_zpow_div_six (k:ℤ) (h:fourPhase^k=1) : (6:ℤ) ∣ k := by
  have h0 : fourPhase≠0 := by
    intro h0
    have h' := fourPhase_cube
    rw [h0] at h'
    norm_num at h' 
  let z : ℂˣ := Units.mk0 fourPhase h0
  have hz : z^k=1 := by
    apply Units.ext
    rw [Units.val_zpow_eq_zpow_val]
    exact h
  have ho : orderOf z=6 := by
    rw [←orderOf_units]
    exact fourPhase_order_six
  have hd := orderOf_dvd_iff_zpow_eq_one.mpr hz
  rw [ho] at hd
  exact hd

theorem actual_four_phase_congruence
    (U S W : Fin 4 → Fin 4 → Matrix (Fin r) (Fin r) ℂ)
    (t : Fin 4 → Fin 4 → Fin 4 → ℤ)
    (hdet : ∀ a b c,(triangle U S W a b c).det=fourPhase^t a b c)
    (ha : ∀ b c,∑ a,t a b c=0)
    (hb : ∀ a c,∑ b,t a b c=0)
    (hc : ∀ a b,∑ c,t a b c=0) :
    ∀ a b c,(3:ℤ)∣t a b c := by
  have h0 : fourPhase≠0 := by
    intro h
    have h' := fourPhase_cube
    rw [h] at h'
    norm_num at h'
  apply centered_cube_mod_six t ha hb hc
  intro a b c a' b' c'
  exact fourPhase_zpow_div_six _ (determinant_cube_zpow U S W t fourPhase h0 hdet a b c a' b' c')



theorem spectralImbalance_bounds
    {H : Matrix (Fin r) (Fin r) ℂ} (hh : H.IsHermitian) :
    -(r:ℤ) ≤ spectralImbalance hh ∧ spectralImbalance hh ≤ r := by
  have h : positiveMultiplicity hh≤r := by
    unfold positiveMultiplicity
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  unfold spectralImbalance
  omega

theorem spectralImbalance_mod_two
    {H : Matrix (Fin r) (Fin r) ℂ} (hh : H.IsHermitian) :
    spectralImbalance hh % 2 = r % 2 := by
  unfold spectralImbalance
  omega

theorem divisible_three_small_even_balance
    {H : Matrix (Fin r) (Fin r) ℂ} (hh : H.IsHermitian)
    (hr:r=2 ∨ r=4) (h3:(3:ℤ)∣spectralImbalance hh) :
    spectralImbalance hh=0 := by
  have hb := spectralImbalance_bounds hh
  have hp := spectralImbalance_mod_two hh
  omega

theorem divisible_three_small_odd_imbalance
    {H : Matrix (Fin r) (Fin r) ℂ} (hh : H.IsHermitian)
    (hr:r=3 ∨ r=5 ∨ r=7) (h3:(3:ℤ)∣spectralImbalance hh) :
    spectralImbalance hh=3 ∨ spectralImbalance hh= -3 := by
  have hb := spectralImbalance_bounds hh
  have hp := spectralImbalance_mod_two hh
  omega



/-- The pair unbiased compression is the actual isometry-unitary relation
on each normalized overlap. -/
theorem actual_edge_unitary
    (s:ℝ) (hs:s≠0) (A B : Fin n → Matrix (Fin d) (Fin r) ℂ)
    (a b : Fin n)
    (hcomp : (B b)ᴴ*A a*(A a)ᴴ*B b=((s:ℂ)⁻¹)^2 • (1:Matrix (Fin r) (Fin r) ℂ)) :
    (edge (s:ℂ) A B a b)ᴴ * edge (s:ℂ) A B a b=1 := by
  unfold edge
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simp only [Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,mul_smul_comm,smul_smul]
  have hcomp' : (B b)ᴴ*A a*((A a)ᴴ*B b)=((s:ℂ)⁻¹)^2 • (1:Matrix (Fin r) (Fin r) ℂ) := by
    simpa only [Matrix.mul_assoc] using hcomp
  rw [hcomp',smul_smul]
  have hsC : (s:ℂ)≠0 := by exact_mod_cast hs
  have he : (s:ℂ)*s*((s:ℂ)⁻¹)^2=1 := by field_simp
  rw [he,one_smul]

theorem actual_triangle_unitary
    (U S W : Fin n → Fin n → Matrix (Fin r) (Fin r) ℂ)
    (a b c : Fin n)
    (hU : (U a b)ᴴ*U a b=1) (hS : (S b c)ᴴ*S b c=1)
    (hW : (W c a)ᴴ*W c a=1) :
    (triangle U S W a b c)ᴴ*triangle U S W a b c=1 := by
  unfold triangle
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul]
  calc
    _ = (W c a)ᴴ * ((S b c)ᴴ * ((U a b)ᴴ*U a b) * S b c) * W c a := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU,Matrix.mul_one,hS,Matrix.mul_one,hW]

/-- The literal triangular isometry word, before taking the Hermitian part. -/
theorem triangle_normalized_word
    (s:ℂ) (A B C : Fin n → Matrix (Fin d) (Fin r) ℂ) (a b c:Fin n) :
    triangle (edge s A B) (edge s B C) (edge s C A) a b c =
      s^3 • ((A a)ᴴ*(B b*(B b)ᴴ*C c*(C c)ᴴ)*A a) := by
  simp only [triangle,edge,smul_mul_assoc,mul_smul_comm,smul_smul,Matrix.mul_assoc]
  congr 1
  ring

/-- The actual selected triple compression of the two opposite cycles
gives the required normalized Hermitian part. -/
theorem actual_triangle_hpart
    (s:ℝ) (hs:s≠0) (A B C : Fin n → Matrix (Fin d) (Fin r) ℂ) (a b c:Fin n)
    (htrip : (A a)ᴴ*(B b*(B b)ᴴ*C c*(C c)ᴴ+C c*(C c)ᴴ*B b*(B b)ᴴ)*A a =
      (2*((s:ℂ)⁻¹)^4) • (1:Matrix (Fin r) (Fin r) ℂ)) :
    triangle (edge (s:ℂ) A B) (edge (s:ℂ) B C) (edge (s:ℂ) C A) a b c +
      (triangle (edge (s:ℂ) A B) (edge (s:ℂ) B C) (edge (s:ℂ) C A) a b c)ᴴ =
      (2*((s⁻¹:ℝ):ℂ)) • (1:Matrix (Fin r) (Fin r) ℂ) := by
  rw [triangle_normalized_word]
  simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    star_pow,Complex.star_def,Complex.conj_ofReal]
  rw [←smul_add]
  have h := htrip
  rw [Matrix.mul_add,Matrix.add_mul] at h
  simp only [Matrix.mul_assoc] at h ⊢
  rw [h,smul_smul]
  have hsC : (s:ℂ)≠0 := by exact_mod_cast hs
  push_cast
  congr 1
  field_simp

/-- End-to-end native even-rank conclusion from actual complete outcome
frames, literal pair compressions and literal selected triple compression,
at the actual normalization s²=n. -/
theorem actual_threefold_even_rank_from_compressions
    (hn:5≤n) (s v:ℝ) (hs:s≠0) (hv:v≠0) (hsq:s^2=n)
    (huv:(s⁻¹)^2+v^2=1)
    (A B C : Fin n → Matrix (Fin d) (Fin r) ℂ)
    (hA : ∑ a,A a*(A a)ᴴ=1) (hB : ∑ b,B b*(B b)ᴴ=1) (hC : ∑ c,C c*(C c)ᴴ=1)
    (hAC : ∀ a c, (A a)ᴴ*C c*(C c)ᴴ*A a=((s:ℂ)⁻¹)^2 • (1:Matrix (Fin r) (Fin r) ℂ))
    (hBA : ∀ b a, (B b)ᴴ*A a*(A a)ᴴ*B b=((s:ℂ)⁻¹)^2 • (1:Matrix (Fin r) (Fin r) ℂ))
    (hCB : ∀ c b, (C c)ᴴ*B b*(B b)ᴴ*C c=((s:ℂ)⁻¹)^2 • (1:Matrix (Fin r) (Fin r) ℂ))
    (htrip : ∀ a b c,
      (A a)ᴴ*(B b*(B b)ᴴ*C c*(C c)ᴴ+C c*(C c)ᴴ*B b*(B b)ᴴ)*A a =
      (2*((s:ℂ)⁻¹)^4) • (1:Matrix (Fin r) (Fin r) ℂ)) :
    Even r ∧ ∀ a b c,
      (triangle (edge (s:ℂ) A B) (edge (s:ℂ) B C) (edge (s:ℂ) C A) a b c).det=1 ∧
      (triangle (edge (s:ℂ) A B) (edge (s:ℂ) B C) (edge (s:ℂ) C A) a b c).trace.im=0 := by
  have hu : (s⁻¹)^2=1/(n:ℝ) := by rw [inv_pow,hsq,one_div]
  apply actual_threefold_even_rank hn s s⁻¹ v hs hv hu huv A B C hA hB hC hAC hBA hCB
  · intro a b c
    exact actual_triangle_hpart s hs A B C a b c (htrip a b c)
  · intro a b c
    exact actual_triangle_unitary _ _ _ a b c
      (actual_edge_unitary s hs A B a b (hBA b a))
      (actual_edge_unitary s hs B C b c (hCB c b))
      (actual_edge_unitary s hs C A c a (hAC a c))



/-- Vanishing imaginary trace of the actual normalized triangle implies
exactly half of the Hermitian involution's eigenvalues are +1. -/
theorem actual_triangle_balanced_multiplicity
    (u v : ℝ) (Z : Matrix (Fin r) (Fin r) ℂ) (hv:v≠0) (huv:u^2+v^2=1)
    (hpart:Z+Zᴴ=(2*(u:ℂ)) • (1:Matrix (Fin r) (Fin r) ℂ))
    (hunit:Zᴴ*Z=1) (htrace:Z.trace.im=0) :
    2*positiveMultiplicity (actual_triangle_hermitian u v Z hpart)=r := by
  have ht := triangle_trace_of_involution u v (involutionOfTriangle u v Z)
    (actual_triangle_hermitian u v Z hpart) (actual_triangle_involution u v Z hv huv hpart hunit)
  rw [from_involution_of_triangle u v Z hv,htrace] at ht
  have h0 : spectralImbalance (actual_triangle_hermitian u v Z hpart)=0 := by
    exact_mod_cast ((mul_eq_zero.mp ht.symm).resolve_left hv)
  unfold spectralImbalance at h0
  omega

/-- Specialization to four outcomes: the actual unitary/Hermitian triangle
matrices and real trace lines force each imbalance to be divisible by 3. -/
theorem actual_four_spectral_congruence
    (U S W : Fin 4 → Fin 4 → Matrix (Fin r) (Fin r) ℂ) (s : ℝ)
    (hpart : ∀ a b c, triangle U S W a b c+(triangle U S W a b c)ᴴ=1)
    (hunit : ∀ a b c, (triangle U S W a b c)ᴴ*triangle U S W a b c=1)
    (ha : ∀ b c,∑ a,(triangle U S W a b c).trace=(s:ℂ)*r)
    (hb : ∀ a c,∑ b,(triangle U S W a b c).trace=(s:ℂ)*r)
    (hc : ∀ a b,∑ c,(triangle U S W a b c).trace=(s:ℂ)*r) :
    ∃ t : Fin 4 → Fin 4 → Fin 4 → ℤ,
      (∀ a b c,(triangle U S W a b c).det=fourPhase^t a b c) ∧
      (∀ a b c,(triangle U S W a b c).trace.im=(Real.sqrt 3/2)*(t a b c:ℝ)) ∧
      ∀ a b c,(3:ℤ)∣t a b c := by
  let u : ℝ := 1/2
  let v : ℝ := Real.sqrt 3/2
  have hv : v≠0 := by dsimp [v]; positivity
  have huv : u^2+v^2=1 := by
    dsimp [u,v]
    have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    nlinarith
  have hpart' (a b c:Fin 4) :
      triangle U S W a b c+(triangle U S W a b c)ᴴ=
      (2*(u:ℂ)) • (1:Matrix (Fin r) (Fin r) ℂ) := by
    rw [hpart]
    norm_num [u]
  let H := fun a b c => involutionOfTriangle u v (triangle U S W a b c)
  have hh (a b c:Fin 4) : (H a b c).IsHermitian :=
    actual_triangle_hermitian u v _ (hpart' a b c)
  have h2 (a b c:Fin 4) : H a b c*H a b c=1 :=
    actual_triangle_involution u v _ hv huv (hpart' a b c) (hunit a b c)
  let t := fun a b c => spectralImbalance (hh a b c)
  have hz : (u:ℂ)+(v:ℂ)*Complex.I≠0 := by
    intro h
    have h' := congrArg Complex.im h
    simp [Complex.mul_im] at h'
    exact hv h'
  have hp : (u:ℂ)+(v:ℂ)*Complex.I=fourPhase := by
    simp [u,v,fourPhase,Complex.ofReal_div]
  have hef (a b c:Fin 4) : fromInvolution u v (H a b c)=triangle U S W a b c :=
    from_involution_of_triangle u v _ hv
  have hdet (a b c:Fin 4) : (triangle U S W a b c).det=fourPhase^t a b c := by
    rw [←hef,←hp]
    exact triangle_det_of_involution u v _ _ (h2 a b c) hz huv
  have him (a b c:Fin 4) : (triangle U S W a b c).trace.im=v*(t a b c:ℝ) := by
    rw [←hef]
    exact triangle_trace_of_involution u v _ _ (h2 a b c)
  obtain ⟨hta,htb,htc⟩ := centered_imbalance_of_trace_lines U S W t v s hv him ha hb hc
  exact ⟨t,hdet,him,actual_four_phase_congruence U S W t hdet hta htb htc⟩


end D5.S3.Quantum.Measurement.HigherUnbiased.ThreefoldDeterminantCore
