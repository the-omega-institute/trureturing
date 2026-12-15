import NativeRatioReach
import NativeGainRH
import NativeExpandingRH
namespace NativePrimeClasses
open NativeWords NativeGainRH NativeExpandingRH NativeRatioReach Filter Real Relation
noncomputable section

def link (E η : ℝ) (i j : ℕ) :=
  ∃ r, possible (squareError i^2) 1 E η r ∧ possible (squareError j^2) 1 E η r

theorem zero (i : ℕ) (E η : ℝ) (he : 0 ≤ E) (ht : 0 ≤ η) (hu : η < 1)
    (a : squareError i^2 ≤ E) : possible (squareError i^2) 1 E η 0 := by
  rw [exactRange _ _ _ _ _ one_ne_zero he ht hu]
  simpa [abs_of_nonneg (sq_nonneg (squareError i))] using a

theorem finiteClasses (E η : ℝ) (he : 0 < E) (ht : 0 ≤ η) (hu : η < 1) :
    ∃ N : ℕ, ∀ i : ℕ, ∃ j ≤ N, EqvGen (link E η) i j := by
  obtain ⟨N,h⟩ := eventually_atTop.mp ((vanishes.pow 2).eventually
    (gt_mem_nhds (by simpa using he : (0:ℝ)^2 < E)))
  refine ⟨N,fun i => ?_⟩
  rcases le_total i N with a|a
  · exact ⟨i,a,.refl _⟩
  · exact ⟨N,le_rfl,.rel _ _ ⟨0,zero i E η he.le ht hu (h i a).le,
      zero N E η he.le ht hu (h N le_rfl).le⟩⟩

theorem tailRH (η : ℝ) (ht : 0 ≤ η) (hu : η < 1) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ i ≥ n, ∀ j ≥ n,
      link ((C*windowRate n)^2) η i j) ↔ RiemannHypothesis := by
  constructor
  · rintro ⟨C,hC,c⟩
    apply (readout_iff_rh ∅ (fun _ => 0)).mp
    apply (dyadic_criterion _ _).mpr
    apply window_rate_of_square
    have p := sub_pos.mpr hu
    refine ⟨√(2/(1-η))*C,by positivity,?_⟩
    filter_upwards [c] with n h
    let B := 2*(C*windowRate n)^2
    have e : (1-η)*squareError n^2 ≤ B+(1+η)*(0:ℝ)^2 := by
      apply ge_of_tendsto (tendsto_const_nhds.add ((vanishes.pow 2).const_mul (1+η)))
      filter_upwards [eventually_ge_atTop n] with j hj
      have a := (overlap _ _ _ _ _ _ (sq_nonneg _) (sq_nonneg _)
        one_ne_zero one_ne_zero (sq_nonneg _) ht hu).mp (h n le_rfl j hj)
      change (1-η)*squareError n^2 ≤ B+(1+η)*squareError j^2
      unfold B
      linarith [le_abs_self (squareError n^2-squareError j^2)]
    apply le_of_sq_le_sq _ (by unfold windowRate; positivity)
    rw [sq_abs,mul_assoc,mul_pow (√(2/(1-η))),sq_sqrt (by positivity : 0 ≤ 2/(1-η)),
      div_mul_eq_mul_div,le_div_iff₀ p]
    unfold B at e
    linarith
  · intro rh
    obtain ⟨C,hC,c⟩ := square_rate rh
    obtain ⟨N,h⟩ := eventually_atTop.mp c
    refine ⟨C,hC,?_⟩
    filter_upwards [decreasing,eventually_ge_atTop N] with n d hn
    have z (i : ℕ) (hi : n ≤ i) : possible (squareError i^2) 1 ((C*windowRate n)^2) η 0 := by
      apply zero _ _ _ (sq_nonneg _) ht hu
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((h i (hn.trans hi)).trans
        (mul_le_mul_of_nonneg_left (d i hi) hC)) 2
    exact fun i hi j hj => ⟨0,z i hi,z j hj⟩

theorem shared (n : ℕ) (E η : ℝ) (he : 0 ≤ E) (ht : 0 ≤ η) (hu : η < 1) :
    (∀ i ≥ n, ∀ j ≥ n, link E η i j) ↔
    ∀ i ≥ n, possible (squareError i^2) 1 E η (E/(1-η)) := by
  constructor
  · intro h i hi
    have e : (1-η)*squareError i^2 ≤ 2*E+(1+η)*(0:ℝ)^2 := by
      apply ge_of_tendsto (tendsto_const_nhds.add ((vanishes.pow 2).const_mul (1+η)))
      filter_upwards [eventually_ge_atTop n] with j hj
      have a := (overlap _ _ _ _ _ _ (sq_nonneg _) (sq_nonneg _)
        one_ne_zero one_ne_zero he ht hu).mp (h i hi j hj)
      change (1-η)*squareError i^2 ≤ 2*E+(1+η)*squareError j^2
      linarith [le_abs_self (squareError i^2-squareError j^2)]
    have p := sub_pos.mpr hu
    have a : squareError i^2 ≤ 2*E/(1-η) := by rw [le_div_iff₀ p]; linarith
    have b : (1-η)*(E/(1-η)) = E := mul_div_cancel₀ E p.ne'
    rw [exactRange _ _ _ _ _ one_ne_zero he ht hu,abs_of_nonneg (div_nonneg he p.le),abs_le]
    rw [mul_div_assoc] at a
    constructor <;> linarith [sq_nonneg (squareError i)]
  · exact fun h i hi j hj => ⟨_,h i hi,h j hj⟩

#print axioms shared
#print axioms finiteClasses
#print axioms tailRH
end
end NativePrimeClasses
