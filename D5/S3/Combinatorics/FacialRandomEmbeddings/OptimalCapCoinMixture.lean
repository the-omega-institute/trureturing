/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/OptimalCapCoinMixture
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/OptimalCapCoinMixture
   mirror-E: none(waiver:literal-cap-sector-binomial-mixture)
   anchors: []
   utility: none
   digest: Exact minimax projection onto coin mixtures using a supporting line in binomial odds. -/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
noncomputable section
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.OptimalCapCoinMixture

theorem bounded_weight_le_positive_part (w d : ℝ) (hw0 : 0≤w) (hw1 : w≤1) :
    w*d≤max d 0 := by
  by_cases hd : 0≤d
  · rw [max_eq_left hd]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hw1) hd]
  · rw [max_eq_right (le_of_not_ge hd)]
    exact mul_nonpos_of_nonneg_of_nonpos hw0 (le_of_not_ge hd)

/-- Dual certificate on the four count bins (zero, one, two, at least three).
It applies to every feasible vector of a coin mixture, including joint
mixtures with atoms at the endpoints. -/
theorem supporting_witness (a A b x y z u v : ℝ)
    (hu : 0≤u ∧ u≤1) (hv : 0≤v ∧ v≤1) (hA : A=a+b)
    (hK : v*x+y≤u*z) :
    v*a+b-u*A ≤
      max (z-A) 0 + max (a-x) 0 + max (b-y) 0 := by
  have h0 := bounded_weight_le_positive_part u (z-A) hu.1 hu.2
  have h1 := bounded_weight_le_positive_part v (a-x) hv.1 hv.2
  have h2 := le_max_left (b-y) 0
  linarith only [h0,h1,h2,hK]

/-- A point on the supporting line which matches target one-count and active
probabilities attains its lower bound. The missing two-count mass equals the
excess >=3 mass. -/
theorem matching_attains (a A b y u v : ℝ) (hy : y≤b)
    (hK : v*a+y=u*A) :
    (v*a+b-u*A = b-y) ∧
    (max (A-A) 0+max (a-a) 0+max (b-y) 0 = b-y) := by
  constructor
  · linarith
  · simp [max_eq_left (sub_nonneg.mpr hy)]

/-- Positive mixtures preserve the common supporting line. -/
theorem finite_mixture_support {ι : Type*} [Fintype ι]
    (w x y z : ι → ℝ) (u v : ℝ) (hw : ∀ i, 0≤w i)
    (h : ∀ i, v*x i+y i≤u*z i) :
    v*(∑ i, w i*x i)+(∑ i, w i*y i)≤u*(∑ i, w i*z i) := by
  rw [Finset.mul_sum, Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hi := mul_le_mul_of_nonneg_left (h i) (hw i)
  linarith only [show w i*(v*x i+y i)=v*(w i*x i)+w i*y i by ring,
    show w i*(u*z i)=u*(w i*z i) by ring,hi]

/-- Exact algebraic passage from a tangent at the chosen odds to the
probability supporting constraint; no derivative computation is assumed
inside this endpoint. -/
theorem odds_tangent_support (q f slope z z₀ h h₀ c : ℝ)
    (hs : 0<slope) (hc : 0≤c) (hq : 0≤q)
    (hf : f=c/slope) (ht : h₀+slope*(z-z₀)≤h) :
    f*(h₀-z₀*slope)*q + c*z*q ≤ f*(h*q) := by
  have hf0 : 0≤f := by rw [hf]; positivity
  have H := mul_le_mul_of_nonneg_right ht (mul_nonneg hf0 hq)
  have HE : f*slope=c := by rw [hf]; field_simp
  rw [← HE]
  nlinarith only [H]

theorem projection_exact (a A b x y z u v : ℝ)
    (hu : 0≤u ∧ u≤1) (hv : 0≤v ∧ v≤1) (ha : A=a+b)
    (hK : v*x+y≤u*z) (yopt : ℝ) (hy : yopt≤b)
    (hstar : v*a+yopt=u*A) :
    (b-yopt ≤ max (z-A) 0 + max (a-x) 0 + max (b-y) 0) ∧
    (max (A-A) 0+max (a-a) 0+max (b-yopt) 0=b-yopt) := by
  obtain ⟨h₁,h₂⟩ := matching_attains a A b yopt u v hy hstar
  exact ⟨h₁ ▸ supporting_witness a A b x y z u v hu hv ha hK,h₂⟩

#print axioms finite_mixture_support
#print axioms odds_tangent_support
#print axioms projection_exact
end D5.S3.Combinatorics.FacialRandomEmbeddings.OptimalCapCoinMixture

namespace D5.S3.Combinatorics.FacialRandomEmbeddings.OptimalCapCoinMixture

/-- Every finite odds polynomial with nonnegative coefficients satisfies the
common supporting line. It includes H(z), whose coefficients are normalized
positive binomial coefficients. -/
theorem nonnegative_polynomial_tangent {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (n : ι → ℕ) (hw : ∀ i, 0≤w i)
    (a x : ℝ) (ha : 0≤a) (hx : 0≤x) :
    (∑ i, w i*a^(n i))+(∑ i, w i*(n i:ℝ)*a^(n i-1))*(x-a)
      ≤ ∑ i, w i*x^(n i) := by
  rw [Finset.sum_mul, ←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have H : a^(n i) + (n i:ℝ)*a^(n i-1)*(x-a) ≤ x^(n i) := by
    have ht : 0 ≤ 2*a+(x-a) := by linarith
    have hp := pow_add_mul_le_add_pow ha ht (n i)
    simpa only [show a+(x-a)=x by ring] using hp
  have P := mul_le_mul_of_nonneg_left H (hw i)
  exact (show w i*a^(n i)+w i*(n i:ℝ)*a^(n i-1)*(x-a) ≤ w i*x^(n i) by
    nlinarith only [P])

#print axioms nonnegative_polynomial_tangent
/-- The normalized active-coin odds polynomial is the binomial sum
with the constant term omitted and one power of the odds cancelled. -/
def activeOdds (m : ℕ) (z : ℝ) : ℝ :=
  ∑ i : Fin m, ((m.choose (i.val+1) : ℝ) / m) * z^i.val

def activeOddsSlope (m : ℕ) (z : ℝ) : ℝ :=
  ∑ i : Fin m, ((m.choose (i.val+1) : ℝ) / m) * i.val * z^(i.val-1)

def oneOdds (m : ℕ) (z : ℝ) : ℝ := (m:ℝ)*z/(1+z)^m

/-- The normalized positive-coefficient polynomial gives a supporting
count inequality for every finite mixture of nonnegative odds. -/
theorem finite_odds_support {ι : Type*} [Fintype ι] (m : ℕ) (hm : 3 ≤ m)
    (z₀ : ℝ) (hz₀ : 0 ≤ z₀) (hs : 0 < activeOddsSlope m z₀)
    (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i) :
    let c := ((m:ℝ)-1)/2
    let u := c / activeOddsSlope m z₀
    let v := u * (activeOdds m z₀ - z₀ * activeOddsSlope m z₀)
    v*(∑ i, w i*oneOdds m (z i)) +
      (∑ i, w i*(c*z i*oneOdds m (z i))) ≤
      u*(∑ i, w i*(activeOdds m (z i)*oneOdds m (z i))) := by
  dsimp only
  apply finite_mixture_support w _ _ _ _ _ hw
  intro i
  let c := ((m:ℝ)-1)/2
  have hc : 0 ≤ c := by
    have hmR : (3:ℝ) ≤ m := by exact_mod_cast hm
    dsimp [c]
    linarith
  have hq : 0 ≤ oneOdds m (z i) := by
    unfold oneOdds
    have hz' := hz i
    positivity
  have ht := nonnegative_polynomial_tangent
    (fun j : Fin m => ((m.choose (j.val+1):ℝ) / m)) (fun j => j.val)
    (fun _ => by positivity) z₀ (z i) hz₀ (hz i)
  change activeOdds m z₀ + activeOddsSlope m z₀ * (z i - z₀) ≤
    activeOdds m (z i) at ht
  exact odds_tangent_support (oneOdds m (z i)) _ _ (z i) z₀
    (activeOdds m (z i)) (activeOdds m z₀) c hs hc hq rfl ht

#print axioms finite_odds_support

def oddsDeficit (m : ℕ) (a b : ℝ) {ι : Type*} [Fintype ι]
    (w z : ι → ℝ) : ℝ :=
  max ((∑ i, w i * (activeOdds m (z i)*oneOdds m (z i))) - (a+b)) 0 +
  max (a - ∑ i, w i * oneOdds m (z i)) 0 +
  max (b - ∑ i, w i * ((((m:ℝ)-1)/2)*(z i)*oneOdds m (z i))) 0

/-- With a feasible odds root and valid witness coefficients, the two-atom
mixture is an attained minimum over finite mixtures of nonnegative odds. -/
theorem finite_odds_optimum {ι : Type*} [Fintype ι]
    (m : ℕ) (hm : 3 ≤ m) (z₀ a b : ℝ) (hz₀ : 0 < z₀) (ha : 0 ≤ a)
    (hroot : activeOdds m z₀ * a = a+b)
    (hq : a ≤ oneOdds m z₀)
    (hs : 0 < activeOddsSlope m z₀)
    (hU : 0 ≤ (((m:ℝ)-1)/2)/activeOddsSlope m z₀ ∧
      (((m:ℝ)-1)/2)/activeOddsSlope m z₀ ≤ 1)
    (hV : 0 ≤ (((m:ℝ)-1)/2)/activeOddsSlope m z₀ *
        (activeOdds m z₀ - z₀*activeOddsSlope m z₀) ∧
      (((m:ℝ)-1)/2)/activeOddsSlope m z₀ *
        (activeOdds m z₀ - z₀*activeOddsSlope m z₀) ≤ 1)
    (hy : (((m:ℝ)-1)/2)*z₀*a ≤ b)
    (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i) :
    b - (((m:ℝ)-1)/2)*z₀*a ≤ oddsDeficit m a b w z ∧
      ∃ W Z : Fin 2 → ℝ, (∀ i, 0 ≤ W i) ∧ (∀ i, 0 ≤ Z i) ∧
        (∑ i, W i)=1 ∧ oddsDeficit m a b W Z = b-(((m:ℝ)-1)/2)*z₀*a := by
  let c := ((m:ℝ)-1)/2
  let slope := activeOddsSlope m z₀
  let u := c/slope
  let v := u*(activeOdds m z₀-z₀*slope)
  have huc : u*slope = c := by
    dsimp [u]
    field_simp [show slope ≠ 0 from ne_of_gt hs]
  have hmatch : v*a+c*z₀*a = u*(a+b) := by
    change u*(activeOdds m z₀-z₀*slope)*a+c*z₀*a = u*(a+b)
    linear_combination u*hroot - (z₀*a)*huc
  constructor
  · unfold oddsDeficit
    have hk := finite_odds_support m hm z₀ hz₀.le hs w z hw hz
    exact (projection_exact a (a+b) b
      (∑ i, w i*oneOdds m (z i))
      (∑ i, w i*(c*z i*oneOdds m (z i)))
      (∑ i, w i*(activeOdds m (z i)*oneOdds m (z i)))
      u v hU hV rfl hk (c*z₀*a) hy hmatch).1
  · let q := oneOdds m z₀
    have hqpos : 0 < q := by
      dsimp [q,oneOdds]
      have hmR : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      positivity
    let p := a/q
    have hp0 : 0 ≤ p := div_nonneg ha hqpos.le
    have hp1 : p ≤ 1 := (div_le_one hqpos).mpr hq
    have hpa : p*q=a := div_mul_cancel₀ _ hqpos.ne'
    refine ⟨![1-p,p], ![0,z₀], ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [hp0, sub_nonneg.mpr hp1]
    · intro i
      fin_cases i <;> simp [hz₀.le]
    · simp [Fin.sum_univ_two]
    · have hzero : oneOdds m 0 = 0 := by simp [oneOdds]
      unfold oddsDeficit
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        hzero, mul_zero, zero_mul, zero_add]
      change max (p*(activeOdds m z₀*q)-(a+b)) 0 +
        max (a-p*q) 0 + max (b-p*(c*z₀*q)) 0 = b-c*z₀*a
      rw [show p*(activeOdds m z₀*q)=a+b by
        calc
          _ = activeOdds m z₀*(p*q) := by ring
          _ = a+b := by rw [hpa,hroot],
        hpa, show p*(c*z₀*q)=c*z₀*a by
          rw [← hpa]
          ring]
      simp [max_eq_left (sub_nonneg.mpr hy)]

#print axioms finite_odds_optimum
end D5.S3.Combinatorics.FacialRandomEmbeddings.OptimalCapCoinMixture
