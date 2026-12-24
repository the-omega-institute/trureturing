/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSeparation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSeparation
   mirror-E: none(waiver:physical-conditionally-capped-sampler)
   anchors: []
   utility: none
   digest: Sharp order of separation from mixed Bernoulli laws via three disjoint cap blocks. -/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped BigOperators
noncomputable section
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSeparation

def moment {ι : Type*} [Fintype ι] (w x : ι → ℝ) (k : ℕ) : ℝ :=
    ∑ i, w i * x i ^ k

end D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSeparation

namespace D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSeparation
/-- If a target has first two pattern probabilities a,b and zero triple mass,
then any coin-mixture within a common error e on these three events has this
strictly positive rational separation. The squared error cancels exactly. -/
theorem three_event_margin (a b p q u e : ℝ)
    (ha : 0<a) (hb : 0<b) (he : 0≤e)
    (hp : p≤a+e) (hq : b-e≤q) (hU : 0≤u ∧ u≤e) (hPSD : q^2≤p*u) :
    b^2/(a+2*b) ≤ e := by
  have hden : 0<a+2*b := by positivity
  apply (div_le_iff₀ hden).2
  by_cases hbe : b≤e
  · have h := mul_nonneg hb.le (show 0≤e-b by linarith)
    have h' := mul_nonneg he ha.le
    nlinarith only [h,h']
  · have hz : 0≤b-e := by linarith
    have hsq : (b-e)^2≤q^2 := by
      have h := mul_nonneg (show 0≤q-(b-e) by linarith) (show 0≤q+(b-e) by linarith)
      nlinarith only [h]
    have hpu : p*u≤(a+e)*e := by
      exact le_trans (mul_le_mul_of_nonneg_right hp hU.1)
        (mul_le_mul_of_nonneg_left hU.2 (by linarith))
    nlinarith only [hsq,hPSD,hpu]

#print axioms three_event_margin
end D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSeparation

namespace D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSeparation

/-- Three disjoint equal-sized blocks combine many physically disjoint
pairs. The inputs q=pairs and p=single-block probabilities are normalized
events on the same conditional model. The finite TV separation is order
1/m rather than the three-single-site order 1/m^4. -/
theorem block_margin (m l p q a b u v w e : ℝ)
    (hm : 6≤m) (hl1 : m/4≤l) (hl2 : 3*l≤m)
    (ha : a=9/(2*m*(m+2))) (hb : b=81/(32*m*(m-1)*(m+2)))
    (hp : p=l*a-l*(l-1)/2*b) (hq : q=l^2*b)
    (he : 0≤e) (hu : u ≤ p+e) (hv : q-e≤v)
    (hw : 0≤w ∧ w≤e) (hPSD : v^2≤u*w) :
    1/(288*m) ≤ e := by
  have hm0 : 0<m := by linarith
  have hm1 : 0<m-1 := by linarith
  have hm2 : 0<m+2 := by linarith
  have hl0 : 0<l := by linarith
  have hlm : 0≤l-1 := by linarith
  have haP : 0<a := by rw [ha]; positivity
  have hbP : 0<b := by rw [hb]; positivity
  have hqP : 0<q := by rw [hq]; positivity
  have hir : l*(l-1)/2*b ≤ (l*a)/2 := by
    rw [ha,hb]
    have H : 81*(l-1)≤144*(m-1) := by linarith
    field_simp [hm0.ne',hm1.ne',hm2.ne']
    nlinarith only [H]
  have hpP : 0<p := by rw [hp]; have h := mul_pos hl0 haP; linarith
  have ht := three_event_margin p q u v w e hpP hqP he hu hv hw hPSD
  have hab : q≤l*a := by
    rw [hq,hb,ha]
    have H : 81*l≤144*(m-1) := by linarith
    field_simp [hm0.ne',hm1.ne',hm2.ne']
    nlinarith only [H]
  have hbA : p+2*q≤9/(2*m) := by
    have H : p≤l*a := by
      rw [hp]
      have h : 0≤l*(l-1)/2*b := by positivity
      linarith only [h]
    have H2 : 3*l*a≤9/(2*m) := by
      rw [ha]
      field_simp [hm0.ne',hm2.ne']
      linarith
    linarith
  have hqA : 1/(8*m)≤q := by
    rw [hq,hb]
    have H : m^2≤16*l^2 := by
      have z := mul_nonneg (show 0≤4*l-m by linarith) (show 0≤4*l+m by positivity)
      nlinarith only [z]
    have Hr : 4*(m-1)*(m+2) ≤ 5*m^2 := by
      have z := mul_nonneg hm0.le (show 0≤m-4 by linarith)
      nlinarith only [z]
    field_simp [hm0.ne',hm1.ne',hm2.ne']
    nlinarith only [H,Hr,sq_nonneg m]
  have sq : (1/(8*m))^2≤q^2 := by
    have z := mul_nonneg (show 0≤q-1/(8*m) by linarith) (show 0≤q+1/(8*m) by positivity)
    nlinarith only [z]
  have head : q^2≤e*(9/(2*m)) := le_trans
    ((div_le_iff₀ (show 0<p+2*q by positivity)).1 ht)
    (mul_le_mul_of_nonneg_left hbA he)
  have last := le_trans sq head
  field_simp [hm0.ne'] at last ⊢
  nlinarith only [last]
#print axioms block_margin
end D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSeparation

namespace D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSeparation

theorem block_size (m : ℕ) (hm : 6≤m) :
    (m:ℝ)/4≤(m/3:ℕ) ∧ 3*((m/3:ℕ):ℝ)≤m := by
  have h1 : m≤4*(m/3) := by omega
  have h2 : 3*(m/3)≤m := by omega
  have h1R : (m:ℝ)≤4*((m/3:ℕ):ℝ) := by exact_mod_cast h1
  refine ⟨by linarith,?_⟩
  exact_mod_cast h2

/-- The probability of at least one success in a block of independent coins
having common success probability p. -/
def blockHit (l : ℕ) (p : ℝ) : ℝ := 1 - (1-p)^l

/-- Three equal-size disjoint block-OR tests separate finite coin mixtures
from the stated cap pattern probabilities. The three individual errors
are bounded by e, as they are under a total variation bound. -/
theorem finite_coin_block_separation {ι : Type*} [Fintype ι]
    (m : ℕ) (hm : 6 ≤ m) (weights coins : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hc : ∀ i, 0 ≤ coins i ∧ coins i ≤ 1)
    (e : ℝ) (he : 0 ≤ e) :
    let l := m / 3
    let a := 9 / (2 * (m:ℝ) * ((m:ℝ)+2))
    let b := 81 / (32 * (m:ℝ) * ((m:ℝ)-1) * ((m:ℝ)+2))
    let p := (l:ℝ)*a - (l:ℝ)*((l:ℝ)-1)/2*b
    let q := (l:ℝ)^2*b
    let x := fun i => blockHit l (coins i)
    |moment weights x 1 - p| ≤ e →
    |moment weights x 2 - q| ≤ e →
    moment weights x 3 ≤ e → 1 / (288*(m:ℝ)) ≤ e := by
  dsimp only
  intro hp hq ht
  let l := m / 3
  let x := fun i => blockHit l (coins i)
  have hx (i : ι) : 0 ≤ x i := by
    unfold x blockHit
    exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (hc i).2) (by linarith [(hc i).1]))
  have hpsd : (moment weights x 2)^2 ≤ moment weights x 1 * moment weights x 3 := by
    unfold moment
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (f := fun i => weights i * x i^1) (g := fun i => weights i * x i^3)
      (r := fun i => weights i * x i^2)
      (fun i _ => mul_nonneg (hw i) (pow_nonneg (hx i) _))
      (fun i _ => mul_nonneg (hw i) (pow_nonneg (hx i) _))
      (fun i _ => le_of_eq (by ring))
  have h3 : 0 ≤ moment weights x 3 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (pow_nonneg (hx i) _)
  rcases abs_le.mp hp with ⟨_, hp⟩
  rcases abs_le.mp hq with ⟨hq, _⟩
  obtain ⟨hl, hbound⟩ := block_size m hm
  exact block_margin m l _ _ _ _ _ _ _ e (by exact_mod_cast hm) hl hbound
    rfl rfl rfl rfl he (by linarith only [hp]) (by linarith only [hq])
    ⟨h3, ht⟩ hpsd

#print axioms finite_coin_block_separation
end D5.S3.Combinatorics.FacialRandomEmbeddings.CapMixtureSeparation
