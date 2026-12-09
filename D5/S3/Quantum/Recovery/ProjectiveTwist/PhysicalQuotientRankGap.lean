/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap
   mirror-E: none(waiver:fixed-calibrated-four-record-rank-gap)
   anchors: []
   utility: none
   digest: A three-mode lower bound excludes every two-spinor Gram from the optimum neighborhood. -/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalQuotientRankGap

/-- The nonpreferred phase readout is controlled directly by the exact dual slack. -/
theorem leakage_bound (d p₀ p₂ p₃ x₁ : ℝ)
    (h₀ : 0≤p₀) (h₂ : 0≤p₂) (h₃ : 0≤p₃) (hx : 0≤x₁)
    (hd : d=(p₀+(9/13)*p₂+(16/39)*p₃)/4+(25/39)*x₁) :
    0≤d ∧ p₀+p₂+p₃≤(39/4)*d := by
  constructor <;> linarith

/-- The squared block identity cancels the mixed and quadratic leakage terms. -/
theorem squared_phase_distance (d t l o r p : ℝ)
    (ht : t=49/156+d) (ho : o≤(4*t-l)*l) (hr : r≤l^2)
    (hp : p^2=(4*d-l)^2+2*o+r) (hl : l≤(39/4)*d) :
    p^2 ≤ 16*d^2+(49/2)*d := by
  calc
    p^2 ≤ (4*d-l)^2+2*((4*t-l)*l)+l^2 := by linarith
    _ = 16*d^2+8*(49/156)*l := by rw [ht]; ring
    _ ≤ 16*d^2+(49/2)*d := by linarith

/-- The exact square gap certifies an error radius of one over four hundred four. -/
theorem frobenius_margin (d p e : ℝ)
    (_hd₀ : 0≤d) (hd : d≤1/404) (hp₀ : 0≤p)
    (hp : p^2≤16*d^2+(49/2)*d)
    (he : e≤2*(p+4*d)) :
    e < 20/39 := by
  have hb : 0 < (10/39:ℝ)-4*d := by linarith
  have hcert : (49/2+80/39)*d < (10/39:ℝ)^2 := by
    nlinarith
  have hsq : p^2 < ((10/39:ℝ)-4*d)^2 := by
    nlinarith
  have hs : p < (10/39:ℝ)-4*d := by
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_left hn hb.le
    have hm' := mul_le_mul_of_nonneg_right hn hp₀
    nlinarith
  linarith

/-- An explicit nonzero kernel witness for two complex rows and three modes. -/
theorem two_rows_have_kernel (a b c d e f : ℂ) :
    ∃ x y z : ℂ, (x≠0 ∨ y≠0 ∨ z≠0) ∧
      a*x+b*y+c*z=0 ∧ d*x+e*y+f*z=0 := by
  by_cases hx : b*f-c*e=0 <;> by_cases hy : c*d-a*f=0 <;> by_cases hz : a*e-b*d=0
  all_goals try
    first
    | exact ⟨b*f-c*e,c*d-a*f,a*e-b*d,Or.inl hx,by ring,by ring⟩
    | exact ⟨b*f-c*e,c*d-a*f,a*e-b*d,Or.inr (Or.inl hy),by ring,by ring⟩
    | exact ⟨b*f-c*e,c*d-a*f,a*e-b*d,Or.inr (Or.inr hz),by ring,by ring⟩
  by_cases ha : a=0
  · by_cases hb : b=0
    · by_cases hc : c=0
      · by_cases hd : d=0
        · exact ⟨1,0,0,Or.inl one_ne_zero,by simp [ha],by simp [hd]⟩
        · exact ⟨e,-d,0,Or.inr (Or.inl (neg_ne_zero.mpr hd)),by simp [ha,hb],by ring⟩
      · exact ⟨c,0,-a,Or.inl hc,by ring,by linear_combination hy⟩
    · exact ⟨b,-a,0,Or.inl hb,by ring,by linear_combination -hz⟩
  · exact ⟨b,-a,0,Or.inr (Or.inl (neg_ne_zero.mpr ha)),by ring,by linear_combination -hz⟩

noncomputable def energy (x y z : ℂ) : ℝ := ‖x‖^2+‖y‖^2+‖z‖^2

noncomputable def reference (x y z : ℂ) : ℝ :=
  (38/13)*‖x‖^2+(22/39)*‖y‖^2+(20/39)*‖z‖^2

theorem energy_pos (x y z : ℂ) (h : x≠0 ∨ y≠0 ∨ z≠0) : 0 < energy x y z := by
  unfold energy
  rcases h with h|h|h
  · have hr := sq_pos_of_pos (norm_pos_iff.mpr h)
    nlinarith [sq_nonneg ‖y‖,sq_nonneg ‖z‖]
  · have hr := sq_pos_of_pos (norm_pos_iff.mpr h)
    nlinarith [sq_nonneg ‖x‖,sq_nonneg ‖z‖]
  · have hr := sq_pos_of_pos (norm_pos_iff.mpr h)
    nlinarith [sq_nonneg ‖x‖,sq_nonneg ‖y‖]

/-- Actual paired complex spinor rows cannot approximate the three positive modes
within the displayed error. No abstract rank assumption is asserted as an input. -/
theorem physical_spinor_excluded (a b c d e f : ℂ) (err : ℝ)
    (herr : err < 20/39)
    (hclose : ∀ x y z : ℂ, reference x y z ≤
      ‖a*x+b*y+c*z‖^2+‖d*x+e*y+f*z‖^2+err*energy x y z) :
    False := by
  obtain ⟨x,y,z,hn,h₁,h₂⟩ := two_rows_have_kernel a b c d e f
  have hp : 0 < energy x y z := energy_pos x y z hn
  have hbad := hclose x y z
  rw [h₁,h₂] at hbad
  simp at hbad
  have hmin : (20/39)*energy x y z ≤ reference x y z := by
    unfold energy reference
    nlinarith [sq_nonneg ‖x‖,sq_nonneg ‖y‖]
  have hineq := mul_lt_mul_of_pos_right herr hp
  linarith

theorem calibrated_rank_two_margin (a b c d e f : ℂ) (δ t l p o r err : ℝ)
    (hd₀ : 0≤δ) (ht : t=49/156+δ) (hp₀ : 0≤p) (hl : l≤(39/4)*δ)
    (ho : o≤(4*t-l)*l) (hr : r≤l^2)
    (hp : p^2=(4*δ-l)^2+2*o+r) (he : err≤2*(p+4*δ))
    (hclose : ∀ x y z : ℂ, reference x y z ≤
      ‖a*x+b*y+c*z‖^2+‖d*x+e*y+f*z‖^2+err*energy x y z) :
    49/156+1/404 < t := by
  by_contra! h
  exact physical_spinor_excluded a b c d e f err
    (frobenius_margin δ p err hd₀ (by linarith) hp₀
      (squared_phase_distance δ t l o r p ht ho hr hp hl) he) hclose


open scoped BigOperators ComplexConjugate

/-- Frobenius perturbation controls every actual complex quadratic evaluation. -/
theorem quadratic_frobenius {α : Type*} [Fintype α]
    (D : α → α → ℂ) (u : α → ℂ) (s : ℝ)
    (hs : 0≤s) (hD : (∑ p : α×α, ‖D p.1 p.2‖^2) ≤ s^2) :
    (∑ p : α×α, conj (u p.1) * D p.1 p.2 * u p.2).re ≤
      s * (∑ i : α, ‖u i‖^2) := by
  let a : α×α → ℝ := fun p => ‖D p.1 p.2‖
  let b : α×α → ℝ := fun p => ‖u p.1‖*‖u p.2‖
  have hb : (∑ p : α×α, b p ^ 2) = (∑ i : α, ‖u i‖^2)^2 := by
    simp only [b,mul_pow]
    rw [← Finset.univ_product_univ, Finset.sum_product]
    change (∑ i : α, ∑ j : α, ‖u i‖ ^ 2 * ‖u j‖ ^ 2) = (∑ i : α, ‖u i‖ ^ 2) ^ 2
    rw [← Finset.sum_mul_sum, pow_two]
  have hnorm : ‖∑ p : α×α, conj (u p.1) * D p.1 p.2 * u p.2‖ ≤
      ∑ p : α×α, a p*b p := by
    convert norm_sum_le Finset.univ (fun p : α×α => conj (u p.1)*D p.1 p.2*u p.2) using 1
    simp only [a,b,Complex.norm_mul,Complex.norm_conj]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  rw [hb] at hCS
  have hq : (∑ p : α×α, a p * b p)^2 ≤ (s*(∑ i : α, ‖u i‖^2))^2 := by
    rw [mul_pow]
    exact hCS.trans (mul_le_mul_of_nonneg_right hD (sq_nonneg _))
  have htot : 0≤s*(∑ i : α, ‖u i‖^2) :=
    mul_nonneg hs (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hpow : (∑ p : α×α, a p * b p) ≤ s*(∑ i : α, ‖u i‖^2) := by
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) htot hq
  exact (Complex.re_le_norm _).trans (hnorm.trans hpow)


def triple (x y z : ℂ) (i : Fin 3) : ℂ :=
  if i = 0 then x else if i = 1 then y else z

noncomputable def geomRef (i j : Fin 3) : ℂ :=
  if i = j then
    if i = 0 then 38/13 else if i = 1 then 22/39 else 20/39
  else 0

noncomputable def gramDifference (u v : Fin 3 → ℂ) (i j : Fin 3) : ℂ :=
  geomRef i j - conj (u i) * u j - conj (v i) * v j

/-- The actual two-row Gram form and the benchmark difference are exact on all
quadratic readouts in the retained three modes. -/
theorem gram_difference_evaluation (u v : Fin 3 → ℂ) (x y z : ℂ) :
    (∑ p : Fin 3 × Fin 3,
      conj (triple x y z p.1) * gramDifference u v p.1 p.2 * triple x y z p.2).re =
      reference x y z - ‖u 0*x+u 1*y+u 2*z‖^2 - ‖v 0*x+v 1*y+v 2*z‖^2 := by
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp only [Fin.sum_univ_three, gramDifference, geomRef, triple]
  norm_num [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.conj_re,Complex.conj_im,reference]
  ring

theorem energy_triple (x y z : ℂ) :
    (∑ i : Fin 3, ‖triple x y z i‖^2) = energy x y z := by
  norm_num [Fin.sum_univ_three,triple,energy]

/-- The final Frobenius test has no pointwise quadratic comparison hypothesis:
it operates on the actual rank-two Gram of the retained rows. -/
theorem actual_matrix_rank_two_margin (u v : Fin 3 → ℂ) (δ t l p o r err : ℝ)
    (hd₀ : 0≤δ) (ht : t=49/156+δ) (hp₀ : 0≤p) (hl : l≤(39/4)*δ)
    (ho : o≤(4*t-l)*l) (hr : r≤l^2)
    (hp : p^2=(4*δ-l)^2+2*o+r) (he : err≤2*(p+4*δ)) (he₀ : 0≤err)
    (hD : (∑ q : Fin 3 × Fin 3, ‖gramDifference u v q.1 q.2‖^2) ≤ err^2) :
    49/156+1/404 < t := by
  apply calibrated_rank_two_margin (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) δ t l p o r err
    hd₀ ht hp₀ hl ho hr hp he
  intro x y z
  have h := quadratic_frobenius (gramDifference u v) (triple x y z) err he₀ hD
  rw [gram_difference_evaluation,energy_triple] at h
  linarith


/-- The rank obstruction persists for a true-source perturbation. The exact
transport errors are stated as measured scalar bounds, not as stationarity. -/
theorem perturbed_error_margin (η δ t l p o r err : ℝ)
    (_hη₀ : 0≤η) (hη : η≤1/20000)
    (hl₀ : 0≤l) (hl : l≤(39/4)*(δ+(41/13)*η))
    (hδ : δ≤1/500) (ht : t=49/156+δ) (hp₀ : 0≤p)
    (ho : o≤(4*t-l)*l) (hr : r≤l^2)
    (hp : p^2=(4*δ-l)^2+2*o+r) (he : err≤2*(p+4*|δ|+8*η)) :
    err < 20/39 := by
  have hδl : -(1/500:ℝ) ≤ δ := by linarith
  have ha : |δ| ≤ 1/500 := abs_le.mpr ⟨hδl,hδ⟩
  have hasq : δ^2 ≤ (1/500:ℝ)^2 := by
    have habs := mul_le_mul ha ha (abs_nonneg δ) (by norm_num : 0≤(1/500:ℝ))
    rwa [← sq, sq_abs, ← sq] at habs
  have hp2 : p^2 ≤ 16*δ^2+8*(49/156)*l := by
    calc
      p^2 ≤ (4*δ-l)^2+2*((4*t-l)*l)+l^2 := by linarith
      _ = 16*δ^2+8*(49/156)*l := by rw [ht]; ring
  have hpr : p < 6/25 := by
    by_contra! hn
    have hmul := mul_le_mul hn hn (by norm_num : 0≤(6/25:ℝ)) hp₀
    nlinarith
  linarith

theorem perturbed_actual_rank_two_margin (u v : Fin 3 → ℂ) (η δ t l p o r err : ℝ)
    (hη₀ : 0≤η) (hη : η≤1/20000)
    (hl₀ : 0≤l) (hl : l≤(39/4)*(δ+(41/13)*η))
    (ht : t=49/156+δ) (hp₀ : 0≤p)
    (ho : o≤(4*t-l)*l) (hr : r≤l^2)
    (hp : p^2=(4*δ-l)^2+2*o+r) (he : err≤2*(p+4*|δ|+8*η)) (he₀ : 0≤err)
    (hD : (∑ q : Fin 3 × Fin 3, ‖gramDifference u v q.1 q.2‖^2) ≤ err^2) :
    49/156+1/500 < t := by
  by_contra! hn
  have herr := perturbed_error_margin η δ t l p o r err hη₀ hη hl₀ hl (by linarith) ht hp₀ ho hr hp he
  apply physical_spinor_excluded (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) err herr
  intro x y z
  have h := quadratic_frobenius (gramDifference u v) (triple x y z) err he₀ hD
  rw [gram_difference_evaluation,energy_triple] at h
  linarith

end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalQuotientRankGap
