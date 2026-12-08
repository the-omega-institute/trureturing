/- GID: D5/S3/Quantum/Analysis/NullConeGravity/FrozenJacobiMeanClassification
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/FrozenJacobiMeanClassification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Evaluation at a unit is the precise condition for a normalized frozen Laurent mean to preserve Jacobi. -/

module

public import D5.S3.Quantum.Analysis.NullConeGravity.WeightedFrozenJacobi
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.FrozenJacobiMeanClassification

open LaurentPolynomial
open D5.S3.Quantum.Analysis.NullConeGravity.WeightedFrozenJacobi

private theorem derivative_coefficient (f : Laurent) (k : ℤ) :
    (euler f).coeff k = (k : ℂ) * f.coeff k := rfl

private theorem euler_add (f g : Laurent) : euler (f + g) = euler f + euler g := by
  apply LaurentPolynomial.ext
  intro k
  simp [derivative_coefficient, AddMonoidAlgebra.coeff_add, mul_add]

private theorem euler_sub (f g : Laurent) : euler (f - g) = euler f - euler g := by
  apply LaurentPolynomial.ext
  intro k
  simp [derivative_coefficient, AddMonoidAlgebra.coeff_sub, mul_sub]

private theorem euler_smul (a : ℂ) (f : Laurent) : euler (a • f) = a • euler f := by
  apply LaurentPolynomial.ext
  intro k
  simp only [derivative_coefficient, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  ring

private theorem euler_monomial (i : ℤ) : euler (T i) = (i : ℂ) • (T i : Laurent) := by
  apply LaurentPolynomial.ext
  intro k
  by_cases hk : i = k
  · subst k
    simp [derivative_coefficient]
  · simp [derivative_coefficient, hk]

private theorem euler_one : euler 1 = 0 := by
  simpa using euler_monomial 0

private theorem coeff_mul_monomial (f : Laurent) (n k : ℤ) :
    (f * T n).coeff k = f.coeff (k - n) := by
  change (f * AddMonoidAlgebra.single n 1).coeff k = f.coeff (k - n)
  simp only [AddMonoidAlgebra.coeff_mul_single_apply, mul_one, sub_eq_add_neg]

private theorem euler_mul_monomial (f : Laurent) (n : ℤ) :
    euler (f * T n) = euler f * T n + f * euler (T n) := by
  apply LaurentPolynomial.ext
  intro k
  rw [derivative_coefficient, coeff_mul_monomial, euler_monomial, mul_smul_comm]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul_monomial,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, derivative_coefficient, Int.cast_sub]
  ring

/-- The Euler derivative satisfies the Leibniz rule on finitely supported Laurent products. -/
private theorem euler_mul (f g : Laurent) : euler (f * g) = euler f * g + f * euler g := by
  induction g using LaurentPolynomial.induction_on' with
  | add g₁ g₂ ih₁ ih₂ =>
    simp only [mul_add, euler_add, ih₁, ih₂]
    abel
  | C_mul_T n a =>
    rw [← LaurentPolynomial.smul_eq_C_mul]
    simp only [mul_smul_comm, euler_smul, euler_mul_monomial, smul_add]

/-- The ordinary bracket of Laurent vector fields. -/
noncomputable def wittBracket (f g : Laurent) : Laurent := f * euler g - g * euler f

/-- The left-nested Jacobi identity for the ordinary Laurent vector-field bracket. -/
private theorem witt_jacobi (f g h : Laurent) :
    wittBracket (wittBracket f g) h + wittBracket (wittBracket g h) f +
      wittBracket (wittBracket h f) g = 0 := by
  simp only [wittBracket, euler_sub, euler_mul]
  ring

private theorem euler_of_center (A : Laurent →ₗ[ℂ] ℂ) (f : Laurent) :
    euler (center A f) = euler f := by
  simp [center, euler_sub, euler_smul, euler_one]

private theorem recenter_bracket (A : Laurent →ₗ[ℂ] ℂ) (f g : Laurent) :
    frozenBracket A f g = wittBracket f (center A g) - A f • euler g := by
  unfold frozenBracket wittBracket
  rw [euler_of_center, euler_of_center]
  simp only [center, sub_mul, smul_mul_assoc, one_mul]
  abel

/-- The frozen Jacobiator equals the sum of the three residual centering terms. -/
private theorem jacobiator_cancellation (A : Laurent →ₗ[ℂ] ℂ) (f g h : Laurent) :
    jacobiator A f g h =
      -(A (frozenBracket A f g) • euler h + A (frozenBracket A g h) • euler f +
        A (frozenBracket A h f) • euler g) := by
  unfold jacobiator
  rw [recenter_bracket A (frozenBracket A f g) h, recenter_bracket A (frozenBracket A g h) f,
    recenter_bracket A (frozenBracket A h f) g]
  have hJacobi := witt_jacobi (center A f) (center A g) (center A h)
  change wittBracket (frozenBracket A f g) (center A h) +
    wittBracket (frozenBracket A g h) (center A f) +
    wittBracket (frozenBracket A h f) (center A g) = 0 at hJacobi
  calc
    _ = (wittBracket (frozenBracket A f g) (center A h) +
        wittBracket (frozenBracket A g h) (center A f) +
        wittBracket (frozenBracket A h f) (center A g)) -
      (A (frozenBracket A f g) • euler h + A (frozenBracket A g h) • euler f +
        A (frozenBracket A h f) • euler g) := by abel
    _ = _ := by rw [hJacobi, zero_sub]

private theorem moments_mul
    (A : Laurent →ₗ[ℂ] ℂ) (hA : A 1 = 1)
    (hoff : ∀ (i j : ℤ), i ≠ 0 → j ≠ 0 → i ≠ j →
      A (T (i + j)) = A (T i) * A (T j)) :
    ∀ (i j : ℤ), A (T (i + j)) = A (T i) * A (T j) := by
  intro i j
  by_cases hi : i = 0
  · subst i
    simp [hA]
  by_cases hj : j = 0
  · subst j
    simp [hA]
  by_cases hij : i = j
  · subst j
    have hinv := hoff i (-i) hi (by omega) (by omega)
    rw [add_neg_cancel, T_zero, hA] at hinv
    have hshift := hoff (i + i) (-i) (by omega) (by omega) (by omega)
    rw [show i + i + -i = i by omega] at hshift
    calc
      A (T (i + i)) = A (T (i + i)) * (A (T i) * A (T (-i))) := by rw [← hinv, mul_one]
      _ = A (T i) * (A (T (i + i)) * A (T (-i))) := by ring
      _ = A (T i) * A (T i) := by rw [← hshift]
  · exact hoff i j hi hj hij

private theorem mul_of_moments
    (A : Laurent →ₗ[ℂ] ℂ)
    (hmom : ∀ (i j : ℤ), A (T (i + j)) = A (T i) * A (T j)) :
    ∀ f g : Laurent, A (f * g) = A f * A g := by
  intro f
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
      intro h
      rw [add_mul, map_add, hf, hg, map_add, add_mul]
  | C_mul_T i a =>
      intro g
      induction g using LaurentPolynomial.induction_on' with
      | add g h hg hh =>
          rw [mul_add, map_add, hg, hh, map_add, mul_add]
      | C_mul_T j b =>
          simp only [← smul_eq_C_mul, smul_mul_assoc, mul_smul_comm,
            map_smul, smul_eq_mul, ← T_add, hmom]
          ring

private noncomputable def momentUnits (A : Laurent →ₗ[ℂ] ℂ) (hA : A 1 = 1)
    (hmom : ∀ (i j : ℤ), A (T (i + j)) = A (T i) * A (T j)) :
    Multiplicative ℤ →* ℂˣ where
  toFun n := {
    val := A (T n.toAdd)
    inv := A (T (-n.toAdd))
    val_inv := by rw [← hmom, add_neg_cancel, T_zero, hA]
    inv_val := by rw [← hmom, neg_add_cancel, T_zero, hA] }
  map_one' := Units.ext (by change A (T 0) = 1; rw [T_zero, hA])
  map_mul' i j := Units.ext (hmom i.toAdd j.toAdd)

private theorem eval_of_moments
    (A : Laurent →ₗ[ℂ] ℂ) (hA : A 1 = 1)
    (hmom : ∀ (i j : ℤ), A (T (i + j)) = A (T i) * A (T j)) :
    ∃ u : ℂˣ, A = LaurentPolynomial.leval ℂ u := by
  let F := momentUnits A hA hmom
  let u := F (Multiplicative.ofAdd 1)
  refine ⟨u, ?_⟩
  have hm (n : ℤ) : A (T n) = (u ^ n).val := by
    change (F (Multiplicative.ofAdd n)).val = (u ^ n).val
    have hn : Multiplicative.ofAdd n = (Multiplicative.ofAdd (1 : ℤ)) ^ n := by
      change n = n • (1 : ℤ)
      simp
    rw [hn, map_zpow]
  apply LinearMap.ext
  intro p
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, map_add, hp, hq]
  | C_mul_T n a =>
      rw [← smul_eq_C_mul, map_smul, map_smul, hm]
      change a • (u ^ n).val = a • (T n : Laurent).smeval u
      rw [smeval_T_pow]

/-- A coefficient of the actual frozen Laurent Jacobiator determined by three frequencies. -/
noncomputable def thirdFrequencyDefect (A : Laurent →ₗ[ℂ] ℂ) (i j k : ℤ) : ℂ :=
  (jacobiator A (T i) (T j) (T k)).coeff k

private theorem mean_of_monomials
    (A : Laurent →ₗ[ℂ] ℂ) (i j : ℤ) :
    A (frozenBracket A (T i) (T j)) =
      ((j : ℂ) - (i : ℂ)) * (A (T (i + j)) - A (T i) * A (T j)) := by
  unfold frozenBracket
  rw [euler_of_center, euler_of_center, euler_monomial, euler_monomial]
  simp only [center, mul_smul_comm, sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul,
    smul_eq_mul, ← LaurentPolynomial.T_add, add_comm j i]
  ring

private theorem isolated_coefficient (A : Laurent →ₗ[ℂ] ℂ) (i j k : ℤ)
    (hik : i ≠ k) (hjk : j ≠ k) :
    thirdFrequencyDefect A i j k =
      -(((j : ℂ) - (i : ℂ)) * (A (T (i + j)) - A (T i) * A (T j)) * (k : ℂ)) := by
  unfold thirdFrequencyDefect
  rw [jacobiator_cancellation, euler_monomial, euler_monomial, euler_monomial]
  simp only [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_smul_apply, LaurentPolynomial.T_apply, hik, hjk, ite_false,
    ite_true, smul_eq_mul, mul_one, mul_zero, add_zero, mean_of_monomials]

private theorem unequal_moments
    (A : Laurent →ₗ[ℂ] ℂ) (hJacobi : ∀ f g h : Laurent, jacobiator A f g h = 0) :
    ∀ (i j : ℤ), i ≠ 0 → j ≠ 0 → i ≠ j →
      A (T (i + j)) = A (T i) * A (T j) := by
  intro i j _ _ hij
  let k := max (max i j) 0 + 1
  have hib : i ≤ max (max i j) 0 := (le_max_left i j).trans (le_max_left _ _)
  have hjb : j ≤ max (max i j) 0 := (le_max_right i j).trans (le_max_left _ _)
  have hik : i ≠ k := by dsimp [k]; omega
  have hjk : j ≠ k := by dsimp [k]; omega
  have hk : k ≠ 0 := by
    have := le_max_right (max i j) 0
    dsimp [k]
    omega
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hd : (j : ℂ) - (i : ℂ) ≠ 0 := by
    refine sub_ne_zero.mpr ?_
    exact_mod_cast Ne.symm hij
  have hh : thirdFrequencyDefect A i j k = 0 := by
    simp [thirdFrequencyDefect, hJacobi]
  rw [isolated_coefficient A i j k hik hjk, neg_eq_zero] at hh
  have hm := (mul_eq_zero.mp hh).resolve_right hkc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hd)

private theorem jacobi_of_mul (A : Laurent →ₗ[ℂ] ℂ) (hA : A 1 = 1)
    (hm : ∀ f g : Laurent, A (f * g) = A f * A g) :
    ∀ f g h : Laurent, jacobiator A f g h = 0 := by
  have hcenter (f : Laurent) : A (center A f) = 0 := by
    simp [center, hA]
  have hbracket (f g : Laurent) : A (frozenBracket A f g) = 0 := by
    simp [frozenBracket, hm, hcenter]
  intro f g h
  simp [jacobiator_cancellation, hbracket]

private theorem eval_multiplicative (u : ℂˣ) :
    ∀ f g : Laurent, (LaurentPolynomial.leval ℂ u) (f * g) =
      (LaurentPolynomial.leval ℂ u) f * (LaurentPolynomial.leval ℂ u) g := by
  apply mul_of_moments
  intro i j
  change (T (i + j) : Laurent).smeval u = (T i : Laurent).smeval u * (T j : Laurent).smeval u
  rw [smeval_T_pow, smeval_T_pow, smeval_T_pow, zpow_add, Units.val_mul]

/-- A normalized Laurent mean preserves the frozen Jacobi identity exactly when it is
multiplicative, equivalently evaluation at a unit. The third distinct frequency measures
the failure of multiplicativity of the other two moments. -/
theorem frozen_jacobi_mean_classification :
    let readout := thirdFrequencyDefect
    ∀ (A : Laurent →ₗ[ℂ] ℂ), A 1 = 1 →
      (∀ (i j k : ℤ), i ≠ k → j ≠ k →
        readout A i j k =
          -(((j : ℂ) - (i : ℂ)) * (A (T (i + j)) - A (T i) * A (T j)) * (k : ℂ))) ∧
      ((∀ f g h : Laurent, jacobiator A f g h = 0) ↔
        ∀ f g : Laurent, A (f * g) = A f * A g) ∧
      ((∀ f g h : Laurent, jacobiator A f g h = 0) ↔
        ∃ u : ℂˣ, A = LaurentPolynomial.leval ℂ u) := by
  dsimp only
  intro A hA
  have hm (hj : ∀ f g h : Laurent, jacobiator A f g h = 0) :
      ∀ (i j : ℤ), A (T (i + j)) = A (T i) * A (T j) :=
    moments_mul A hA (unequal_moments A hj)
  refine ⟨isolated_coefficient A, ⟨fun hj => mul_of_moments A (hm hj), jacobi_of_mul A hA⟩,
    ⟨fun hj => eval_of_moments A hA (hm hj), ?_⟩⟩
  rintro ⟨u, hu⟩
  exact jacobi_of_mul A hA (hu ▸ eval_multiplicative u)

end D5.S3.Quantum.Analysis.NullConeGravity.FrozenJacobiMeanClassification
