/- GID: D5/S3/Observer/Hilbert/NymanFiniteSynthesisInjective
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/NymanFiniteSynthesisInjective
   mirror-E: none(waiver:universal-hilbert-theorem)
   anchors: []
   utility: none
   digest: Reciprocal integer cells recover every coefficient of finite Nyman synthesis. -/

import OmegaBuild.Commands
import D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance

/-! Finite fractional-reciprocal synthesis is injective by recovery on reciprocal integer cells. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective

open Set MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators
open D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance
open D5.S3.Observer.Hilbert.FiniteSynthesisGramDistance
open D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct

private def slope (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) : ℂ :=
  ∑ i : Fin N, c i / ((i.val + 1 : ℕ) : ℂ)

private def floorMoment (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) (m : ℕ) : ℂ :=
  ∑ i : Fin N, c i * ((m / (i.val + 1) : ℕ) : ℂ)

private theorem synthesis_representative (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) :
    (synthesis N c : ℝ → ℂ) =ᵐ[positiveMeasure]
      fun x => ∑ i : Fin N, c i *
        ((Int.fract (1 / (((i.val + 1 : ℕ) : ℝ) * x)) : ℝ) : ℂ) := by
  rw [synthesis_apply]
  have hs : ∀ i : Fin N,
      (c i • sourceVector (i.val + 1) (by omega) : Carrier) =ᵐ[positiveMeasure]
        fun x => c i * ((Int.fract (1 / (((i.val + 1 : ℕ) : ℝ) * x)) : ℝ) : ℂ) := by
    intro i
    filter_upwards [Lp.coeFn_smul (c i) (sourceVector (i.val + 1) (by omega)),
      sourceVector_coe_ae (i.val + 1) (by omega)] with x hsm hsrc
    simpa only [Pi.smul_apply, smul_eq_mul, hsrc] using hsm
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun i : Fin N => c i • sourceVector (i.val + 1) (by omega)),
    Filter.eventually_all.mpr hs] with x hsum hx
  simpa only [Finset.sum_apply, hx] using hsum

private theorem cell_identity (N : ℕ) (c : EuclideanSpace ℂ (Fin N))
    (m : ℕ) {x : ℝ} (hm : (m : ℝ) ≤ 1 / x)
    (hm' : 1 / x < (m : ℝ) + 1) :
    (∑ i : Fin N, c i *
      ((Int.fract (1 / (((i.val + 1 : ℕ) : ℝ) * x)) : ℝ) : ℂ)) =
      slope N c / (x : ℂ) - floorMoment N c m := by
  have hfloor : ⌊1 / x⌋ = (m : ℤ) := Int.floor_eq_iff.mpr (by
    simpa only [Int.cast_natCast] using And.intro hm hm')
  have hf (i : Fin N) :
      Int.fract (1 / (((i.val + 1 : ℕ) : ℝ) * x)) =
        1 / (((i.val + 1 : ℕ) : ℝ) * x) - ((m / (i.val + 1) : ℕ) : ℝ) := by
    rw [Int.fract]
    congr 1
    have he : 1 / (((i.val + 1 : ℕ) : ℝ) * x) =
        (1 / x) / ((i.val + 1 : ℕ) : ℝ) := by
      simp only [div_div, mul_comm]
    rw [he, Int.floor_div_natCast, hfloor]
    simpa only [Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_ediv m (i.val + 1)).symm
  unfold slope floorMoment
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hf]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem zero_cell_relation (N : ℕ) (c : EuclideanSpace ℂ (Fin N))
    (hz : (fun x => ∑ i : Fin N, c i *
      ((Int.fract (1 / (((i.val + 1 : ℕ) : ℝ) * x)) : ℝ) : ℂ)) =ᵐ[positiveMeasure] 0)
    (m : ℕ) : ∃ x : ℝ, 0 < x ∧ slope N c / (x : ℂ) = floorMoment N c m := by
  let a : ℝ := 1 / ((m : ℝ) + 1)
  let b : ℝ := 1 / ((m : ℝ) + 1 / 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by
    dsimp [a, b]
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith
  have hsub : Ioo a b ⊆ Ioi (0 : ℝ) := fun x hx => ha.trans hx.1
  have hvol : positiveMeasure (Ioo a b) ≠ 0 := by
    rw [positiveMeasure, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr hsub, Real.volume_Ioo]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
  obtain ⟨x, hx, hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol
    (ae_restrict_of_ae hz)
  have hx0 : 0 < x := hsub hx
  have hmx : (m : ℝ) ≤ 1 / x := by
    have hb : x * ((m : ℝ) + 1 / 2) < 1 :=
      (lt_div_iff₀ (by positivity)).mp hx.2
    apply (le_div_iff₀ hx0).mpr
    nlinarith
  have hmx' : 1 / x < (m : ℝ) + 1 := by
    apply (div_lt_iff₀ hx0).mpr
    have ha' : 1 < x * ((m : ℝ) + 1) :=
      (div_lt_iff₀ (by positivity)).mp hx.1
    nlinarith
  refine ⟨x, hx0, ?_⟩
  have hc := cell_identity N c m hmx hmx'
  have hzero : (∑ i : Fin N, c i *
      ((Int.fract (1 / (((i.val + 1 : ℕ) : ℝ) * x)) : ℝ) : ℂ)) = 0 := by
    simpa using hz
  rw [hzero] at hc
  exact sub_eq_zero.mp hc.symm

private theorem coefficients_zero (N : ℕ) (c : EuclideanSpace ℂ (Fin N))
    (hc : synthesis N c = 0) : c = 0 := by
  have hz : (fun x => ∑ i : Fin N, c i *
      ((Int.fract (1 / (((i.val + 1 : ℕ) : ℝ) * x)) : ℝ) : ℂ)) =ᵐ[positiveMeasure] 0 := by
    have hr := synthesis_representative N c
    rw [hc] at hr
    exact hr.symm.trans (Lp.coeFn_zero ℂ 2 positiveMeasure)
  have hA : slope N c = 0 := by
    obtain ⟨x, hx, he⟩ := zero_cell_relation N c hz 0
    have he' : slope N c / (x : ℂ) = 0 := by simpa [floorMoment] using he
    exact ((div_eq_zero_iff).mp he').resolve_right (by exact_mod_cast hx.ne')
  have hB (m : ℕ) : floorMoment N c m = 0 := by
    obtain ⟨x, hx, he⟩ := zero_cell_relation N c hz m
    simpa [hA] using he.symm
  have hcoeff : ∀ k : ℕ, ∀ hk : k < N, c ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have htri : floorMoment N c (k + 1) = c ⟨k, hk⟩ := by
        unfold floorMoment
        rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin N)]
        · simp
        · intro i hi hne
          by_cases hil : i.val < k
          · have hci : c i = 0 := by simpa using ih i.val hil i.isLt
            rw [hci, zero_mul]
          · have hki : k + 1 < i.val + 1 := by
              have hiv : i.val ≠ k := fun he => hne (Fin.ext he)
              omega
            simp [Nat.div_eq_of_lt hki]
        · simp
      rw [← htri]
      exact hB (k + 1)
  ext i
  exact hcoeff i.val i.isLt

/-- Finite arithmetic fractional-reciprocal synthesis loses no coefficient. -/
theorem synthesis_injective (N : ℕ) : Function.Injective (synthesis N) := by
  intro c d h
  apply sub_eq_zero.mp
  apply coefficients_zero N (c - d)
  simp only [map_sub, h, sub_self]

/-- Every actual finite Nyman Gram operator is invertible, and its inverse gives the distance. -/
theorem finite_gram_distance_inverse (N : ℕ) :
    ∃ G : EuclideanSpace ℂ (Fin N) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin N),
      G.toLinearMap = gramOperator N ∧
        (distance N ^ 2 : ℂ) = 1 - inner ℂ (correlations N)
          (G.symm (correlations N)) := by
  have hker : (gramOperator N).ker = ⊥ := by
    rw [show (gramOperator N).ker = (synthesis N).ker from
      (synthesis N).ker_adjoint_comp_self]
    exact LinearMap.ker_eq_bot.mpr (synthesis_injective N)
  have hbij : Function.Bijective (gramOperator N) :=
    ⟨LinearMap.ker_eq_bot.mp hker,
      LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker)⟩
  let G := LinearEquiv.ofBijective (gramOperator N) hbij
  refine ⟨G, rfl, ?_⟩
  exact (nyman_beurling_finite_gram_distance N).2.2 G rfl

#print axioms synthesis_injective
#print axioms finite_gram_distance_inverse

#check synthesis_injective 0
#check synthesis_injective 3
#check finite_gram_distance_inverse 0

end D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective
