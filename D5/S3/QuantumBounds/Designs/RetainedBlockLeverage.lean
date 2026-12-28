/- GID: D5/S3/QuantumBounds/Designs/RetainedBlockLeverage
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/Designs/RetainedBlockLeverage
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bounds for regularized block scores retaining the omitted keys. -/

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace D5.S3.QuantumBounds.Designs.RetainedBlockLeverage

open scoped BigOperators
open Finset InnerProductSpace

variable {E I A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype A] [DecidableEq I]

/-- The block's own squared projection energy divided by the regularized total. -/
noncomputable def score (key : A → E) (owner : A → I) (i : I) (v : E) : ℝ :=
  (∑ a, if owner a = i then ⟪key a, v⟫_ℝ ^ 2 else 0) /
    (‖v‖ ^ 2 + ∑ a, ⟪key a, v⟫_ℝ ^ 2)

private noncomputable def regularized (key : A → E) : E →ₗ[ℝ] E :=
  LinearMap.id + ∑ a, (rankOne ℝ (key a) (key a)).toLinearMap

omit [FiniteDimensional ℝ E] in
private theorem regularized_symmetric (key : A → E) : (regularized key).IsSymmetric := by
  intro x y
  simp only [regularized, LinearMap.add_apply, LinearMap.id_apply, LinearMap.sum_apply,
    ContinuousLinearMap.coe_coe, inner_add_left, inner_add_right,
    sum_inner, inner_sum, inner_left_rankOne_apply, inner_right_rankOne_apply]

omit [FiniteDimensional ℝ E] in
private theorem regularized_energy (key : A → E) (v : E) :
    ⟪regularized key v, v⟫_ℝ = ‖v‖ ^ 2 + ∑ a, ⟪key a, v⟫_ℝ ^ 2 := by
  simp only [regularized, LinearMap.add_apply, LinearMap.id_apply, LinearMap.sum_apply,
    ContinuousLinearMap.coe_coe, inner_add_left, sum_inner, inner_left_rankOne_apply,
    real_inner_self_eq_norm_sq]
  congr 1
  exact sum_congr rfl fun a _ => by rw [real_inner_comm v (key a), pow_two]

private noncomputable def basis (key : A → E) :=
  (regularized_symmetric key).eigenvectorBasis (rfl :
    Module.finrank ℝ E = Module.finrank ℝ E)

private noncomputable def eigenweight (key : A → E) (l : Fin (Module.finrank ℝ E)) : ℝ :=
  1 + ∑ a, ⟪key a, basis key l⟫_ℝ ^ 2

private theorem eigenweight_positive (key : A → E) (l) : 0 < eigenweight key l :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => sq_nonneg _)

private theorem basis_eigenweight (key : A → E) (l) :
    regularized key (basis key l) = eigenweight key l • basis key l := by
  have h := (regularized_symmetric key).apply_eigenvectorBasis rfl l
  change regularized key (basis key l) =
    (regularized_symmetric key).eigenvalues rfl l • basis key l at h
  have he := congrArg (fun z => ⟪z, basis key l⟫_ℝ) h
  rw [regularized_energy, real_inner_smul_left, real_inner_self_eq_norm_sq,
    (basis key).norm_eq_one, one_pow, mul_one] at he
  rw [h, ← he]
  rfl

private theorem sum_basis_sq (key : A → E) (v : E) :
    (∑ l, ⟪v, basis key l⟫_ℝ ^ 2) = ‖v‖ ^ 2 := by
  simpa only [pow_two, ← real_inner_comm v, real_inner_self_eq_norm_mul_norm] using
    (basis key).sum_inner_mul_inner v v

private theorem weighted_energy (key : A → E) (v : E) :
    (∑ l, eigenweight key l * ⟪v, basis key l⟫_ℝ ^ 2) =
      ‖v‖ ^ 2 + ∑ a, ⟪key a, v⟫_ℝ ^ 2 := by
  rw [← regularized_energy, ← (basis key).sum_inner_mul_inner (regularized key v) v]
  apply sum_congr rfl
  intro l _
  rw [regularized_symmetric key v, basis_eigenweight, real_inner_smul_right,
    real_inner_comm (basis key l) v, pow_two, mul_assoc]

private theorem ridge_comparison (key : A → E) (v z : E) :
    ⟪z, v⟫_ℝ ^ 2 ≤
      (‖v‖ ^ 2 + ∑ a, ⟪key a, v⟫_ℝ ^ 2) *
        ∑ l, ⟪z, basis key l⟫_ℝ ^ 2 / eigenweight key l := by
  rw [← weighted_energy]
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (r := fun l => ⟪v, basis key l⟫_ℝ * ⟪basis key l, z⟫_ℝ)
    (f := fun l => eigenweight key l * ⟪v, basis key l⟫_ℝ ^ 2)
    (g := fun l => ⟪z, basis key l⟫_ℝ ^ 2 / eigenweight key l)
    (fun l _ => mul_nonneg (eigenweight_positive key l).le (sq_nonneg _))
    (fun l _ => div_nonneg (sq_nonneg _) (eigenweight_positive key l).le)
    (fun l _ => by
      rw [real_inner_comm z (basis key l)]
      field_simp [(eigenweight_positive key l).ne']
      ring_nf
      rfl)
  rw [(basis key).sum_inner_mul_inner, real_inner_comm z v] at h
  exact h

private theorem score_le (key : A → E) (owner : A → I) (i : I) (v : E) :
    score key owner i v ≤ ∑ a,
      if owner a = i then ∑ l, ⟪key a, basis key l⟫_ℝ ^ 2 / eigenweight key l else 0 := by
  by_cases hv : v = 0
  · subst v
    simp only [score, inner_zero_right, zero_pow (by decide : 2 ≠ 0), ite_self,
      sum_const_zero, zero_div]
    exact sum_nonneg fun a _ => by
      split
      · exact sum_nonneg fun l _ => div_nonneg (sq_nonneg _) (eigenweight_positive key l).le
      · exact le_refl _
  have hden : 0 < ‖v‖ ^ 2 + ∑ a, ⟪key a, v⟫_ℝ ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr hv) _) (sum_nonneg fun _ _ => sq_nonneg _)
  apply (div_le_iff₀ hden).mpr
  rw [mul_comm, mul_sum]
  refine sum_le_sum fun a _ => ?_
  split_ifs with ha
  · exact ridge_comparison key v (key a)
  · simp

private theorem sqrt_chord {m x : ℝ} (hm : 0 ≤ m) (hx : 1 ≤ x) (hx' : x ≤ 1 + m) :
    1 + (x - 1) / (Real.sqrt (1 + m) + 1) ≤ Real.sqrt x := by
  have h1 : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have h2 := Real.sqrt_le_sqrt hx'
  have h3 := Real.sq_sqrt (zero_le_one.trans hx)
  have h4 : 0 < Real.sqrt (1 + m) + 1 := by positivity
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ h4]
  nlinarith only [h3, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

private noncomputable def omittedWeight (key : A → E) (owner : A → I) (s : Finset I)
    (l : Fin (Module.finrank ℝ E)) : ℝ :=
  1 + ∑ a ∈ univ.filter (fun a => owner a ∉ s), ⟪key a, basis key l⟫_ℝ ^ 2

private theorem sum_eigenweight (key : A → E) :
    ∑ l, eigenweight key l = (Module.finrank ℝ E : ℝ) + ∑ a, ‖key a‖ ^ 2 := by
  simp only [eigenweight, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  rw [sum_comm]
  exact congrArg (_ + ·) (sum_congr rfl fun a _ => sum_basis_sq key (key a))

private theorem sum_omittedWeight (key : A → E) (owner : A → I) (s : Finset I) :
    ∑ l, omittedWeight key owner s l =
      (Module.finrank ℝ E : ℝ) +
        ∑ a ∈ univ.filter (fun a => owner a ∉ s), ‖key a‖ ^ 2 := by
  simp only [omittedWeight, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  rw [sum_comm]
  exact congrArg (_ + ·) (sum_congr rfl fun a _ => sum_basis_sq key (key a))

private theorem sum_score_le (key : A → E) (owner : A → I) (v : I → E) (s : Finset I) :
    ∑ i ∈ s, score key owner i (v i) ≤
      (Module.finrank ℝ E : ℝ) -
        ∑ l, omittedWeight key owner s l / eigenweight key l := by
  calc
    _ ≤ ∑ i ∈ s, ∑ a,
      if owner a = i then ∑ l, ⟪key a, basis key l⟫_ℝ ^ 2 / eigenweight key l else 0 :=
      sum_le_sum fun i _ => score_le key owner i (v i)
    _ = ∑ a ∈ univ.filter (fun a => owner a ∈ s),
        ∑ l, ⟪key a, basis key l⟫_ℝ ^ 2 / eigenweight key l := by
      rw [sum_comm, sum_filter]
      apply sum_congr rfl
      intro a ha
      rw [sum_ite_eq]
    _ = ∑ l, (eigenweight key l - omittedWeight key owner s l) / eigenweight key l := by
      rw [sum_comm]
      apply sum_congr rfl
      intro l _
      rw [← sum_div]
      congr 1
      simp only [eigenweight, omittedWeight, add_sub_add_left_eq_sub]
      have hh := sum_filter_add_sum_filter_not univ (fun a => owner a ∈ s)
        (fun a => ⟪key a, basis key l⟫_ℝ ^ 2)
      linarith only [hh]
    _ = _ := by
      have hones (l) : eigenweight key l / eigenweight key l = 1 :=
        div_self (eigenweight_positive key l).ne'
      simp only [sub_div, hones, sum_sub_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- In a sum of selected block scores, all keys are retained in every denominator.
The omitted squared norms give a correction to the dimension bound. -/
theorem retained_bound (key : A → E) (owner : A → I) (v : I → E) (s : Finset I) :
    let d : ℝ := Module.finrank ℝ E
    let m := ∑ a ∈ univ.filter (fun a => owner a ∉ s), ‖key a‖ ^ 2
    ∑ i ∈ s, score key owner i (v i) ≤
      d - (d - 1 + Real.sqrt (1 + m)) ^ 2 / (d + ∑ a, ‖key a‖ ^ 2) := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let m := ∑ a ∈ univ.filter (fun a => owner a ∉ s), ‖key a‖ ^ 2
  let weight := eigenweight key
  let μ := omittedWeight key owner s
  let t := d + ∑ a, ‖key a‖ ^ 2
  change ∑ i ∈ s, score key owner i (v i) ≤ d - (d - 1 + Real.sqrt (1 + m)) ^ 2 / t
  have hm : 0 ≤ m := sum_nonneg fun _ _ => sq_nonneg _
  have ht : 0 ≤ t := add_nonneg (by positivity : 0 ≤ d) (sum_nonneg fun _ _ => sq_nonneg _)
  have hμ (l) : 1 ≤ μ l := le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  have hμtop (l) : μ l ≤ 1 + m := by
    apply add_le_add_right
    apply sum_le_sum
    intro a _
    have h := real_inner_mul_inner_self_le (key a) (basis key l)
    simpa [← pow_two, real_inner_self_eq_norm_sq, (basis key).norm_eq_one] using h
  have hroot (l) : 1 + (μ l - 1) / (Real.sqrt (1 + m) + 1) ≤ Real.sqrt (μ l) :=
    sqrt_chord hm (hμ l) (hμtop l)
  have hroots : d - 1 + Real.sqrt (1 + m) ≤ ∑ l, Real.sqrt (μ l) := by
    have h := sum_le_sum (s := univ) (fun l _ => hroot l)
    simp only [sum_add_distrib, ← sum_div, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← show d = (Module.finrank ℝ E : ℝ) from rfl] at h
    have hμsum : ∑ l, μ l = d + m := sum_omittedWeight key owner s
    rw [hμsum, add_sub_cancel_left] at h
    have hden : 0 < Real.sqrt (1 + m) + 1 := by positivity
    have hnorm : m / (Real.sqrt (1 + m) + 1) = Real.sqrt (1 + m) - 1 := by
      apply (div_eq_iff hden.ne').mpr
      nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ 1 + m)]
    rw [hnorm] at h
    linarith only [h]
  have hrootnonneg : 0 ≤ d - 1 + Real.sqrt (1 + m) := by
    have hs := Real.sqrt_le_sqrt (show 1 ≤ 1 + m by linarith)
    rw [Real.sqrt_one] at hs
    have hd : 0 ≤ d := by positivity
    linarith only [hs, hd]
  have hrootcs := sq_sum_div_le_sum_sq_div univ (fun l => Real.sqrt (μ l))
    (g := weight) (fun l _ => eigenweight_positive key l)
  simp_rw [Real.sq_sqrt (zero_le_one.trans (hμ _))] at hrootcs
  have hweightSum : ∑ l, weight l = t := sum_eigenweight key
  rw [hweightSum] at hrootcs
  have hbound := (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hrootnonneg hroots 2) ht).trans hrootcs
  exact (sum_score_le key owner v s).trans (sub_le_sub_left hbound _)


private theorem eigenweight_constant_of_inverse_sum (key : A → E)
    (hd : 0 < (Module.finrank ℝ E : ℝ))
    (h : ∑ l, 1 / eigenweight key l =
      (Module.finrank ℝ E : ℝ) ^ 2 / ((Module.finrank ℝ E : ℝ) + ∑ a, ‖key a‖ ^ 2)) :
    ∀ l, eigenweight key l =
      ((Module.finrank ℝ E : ℝ) + ∑ a, ‖key a‖ ^ 2) / Module.finrank ℝ E := by
  let d : ℝ := Module.finrank ℝ E
  let t := d + ∑ a, ‖key a‖ ^ 2
  let c := t / d
  let weight := eigenweight key
  change ∑ l, 1 / weight l = d ^ 2 / t at h
  have ht : 0 < t := add_pos_of_pos_of_nonneg hd (sum_nonneg fun _ _ => sq_nonneg _)
  have hsum : ∑ l, (weight l - c) ^ 2 / weight l = 0 := by
    have hsplit (l) : (weight l - c) ^ 2 / weight l =
        weight l - 2 * c + c ^ 2 * (1 / weight l) := by
      have hn : weight l ≠ 0 := (eigenweight_positive key l).ne'
      field_simp [hn]
      ring
    simp only [hsplit, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [show ∑ l, weight l = t from sum_eigenweight key, h]
    change t - 2 * (d * (t / d)) + (t / d) ^ 2 * (d ^ 2 / t) = 0
    have hd' : d ≠ 0 := hd.ne'
    have cancel : d * (t / d) = t := by rw [mul_comm d, div_mul_cancel₀ t hd']
    have ratio : (t / d) ^ 2 * (d ^ 2 / t) = t := by
      field_simp [hd', ht.ne']
    rw [cancel, ratio]
    ring
  intro l
  have hz := (sum_eq_zero_iff_of_nonneg
    (s := univ) fun a _ => div_nonneg (sq_nonneg (weight a - c))
      (eigenweight_positive key a).le).mp hsum l (mem_univ l)
  have hz' : (weight l - c) ^ 2 = 0 :=
    (div_eq_zero_iff.mp hz).resolve_right (eigenweight_positive key l).ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz')

variable {J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

private noncomputable def localEnergy (key : I × J → E) (i : I) (x : E) : ℝ :=
  ∑ j, ⟪key (i, j), x⟫_ℝ ^ 2

private noncomputable def totalEnergy (key : I × J → E) (x : E) : ℝ :=
  ∑ a, ⟪key a, x⟫_ℝ ^ 2

omit [FiniteDimensional ℝ E] [Nonempty I] [Nonempty J] in
private theorem unit_score (key : I × J → E) (i : I) (v : E) (hv : ‖v‖ = 1) :
    score key Prod.fst i v = localEnergy key i v / (1 + totalEnergy key v) := by
  unfold score localEnergy totalEnergy
  rw [hv, one_pow, Fintype.sum_prod_type]
  congr 1
  have h (k : I) : (∑ j : J, if k = i then ⟪key (k, j), v⟫_ℝ ^ 2 else 0) =
      if k = i then ∑ j : J, ⟪key (k, j), v⟫_ℝ ^ 2 else 0 := by
    split_ifs <;> simp_all
  simp_rw [h]
  rw [sum_ite_eq']
  simp

omit [FiniteDimensional ℝ E] [DecidableEq I] [Fintype I] [Nonempty I] [Nonempty J] in
private theorem localEnergy_le (key : I × J → E) (hu : ∀ a, ‖key a‖ = 1)
    (i : I) (v : E) (hv : ‖v‖ = 1) :
    localEnergy key i v ≤ Fintype.card J := by
  calc
    _ ≤ ∑ _ : J, (1 : ℝ) := by
      refine sum_le_sum fun j _ => ?_
      have h := real_inner_mul_inner_self_le (key (i, j)) v
      simpa [← pow_two, real_inner_self_eq_norm_sq, hu _, hv] using h
    _ = _ := by simp

omit [FiniteDimensional ℝ E] in
private theorem unit_sq_iff (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪x, y⟫_ℝ ^ 2 = 1 ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    rcases (sq_eq_one_iff.mp h) with hp | hn
    · exact Or.inl ((inner_eq_one_iff_of_norm_eq_one hx hy).mp hp)
    · exact Or.inr ((inner_eq_neg_one_iff_of_norm_eq_one hx hy).mp hn)
  · rintro (rfl | rfl)
    · simp [hy]
    · simp [inner_neg_left, hy]

omit [FiniteDimensional ℝ E] [DecidableEq I] [Fintype I] [Nonempty I] [Nonempty J] in
private theorem localEnergy_eq_iff (key : I × J → E) (hu : ∀ a, ‖key a‖ = 1)
    (i : I) (v : E) (hv : ‖v‖ = 1) :
    localEnergy key i v = Fintype.card J ↔ ∀ j, key (i, j) = v ∨ key (i, j) = -v := by
  have hle (j : J) (_ : j ∈ (univ : Finset J)) : ⟪key (i, j), v⟫_ℝ ^ 2 ≤ (1 : ℝ) := by
    have h := real_inner_mul_inner_self_le (key (i, j)) v
    simpa [← pow_two, real_inner_self_eq_norm_sq, hu _, hv] using h
  rw [localEnergy, ← show (∑ _ : J, (1 : ℝ)) = Fintype.card J by simp,
    sum_eq_sum_iff_of_le hle]
  simp only [mem_univ, forall_true_left, unit_sq_iff _ _ (hu _) hv]

omit [FiniteDimensional ℝ E] [DecidableEq I] [Nonempty I] [Nonempty J] in
private theorem aligned_totalEnergy (key : I × J → E) (v : I → E)
    (ha : ∀ i j, key (i, j) = v i ∨ key (i, j) = -v i) (x : E) :
    totalEnergy key x = (Fintype.card J : ℝ) * ∑ i, ⟪v i, x⟫_ℝ ^ 2 := by
  rw [totalEnergy, Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro i _
  have h (j) : ⟪key (i, j), x⟫_ℝ ^ 2 = ⟪v i, x⟫_ℝ ^ 2 := by
    rcases ha i j with hp | hn
    · rw [hp]
    · simp [hn, inner_neg_left]
  simp only [h, sum_const, card_univ, nsmul_eq_mul]

private theorem dimension_bound (key : I × J → E) (v : I → E)
    (hu : ∀ a, ‖key a‖ = 1) (hv : ∀ i, ‖v i‖ = 1) :
    let d : ℝ := Module.finrank ℝ E
    let n : ℝ := Fintype.card I
    let b : ℝ := Fintype.card J
    (∑ i, score key Prod.fst i (v i)) ≤ n * b * d / (n * b + d) ∧
    ((∑ i, score key Prod.fst i (v i)) = n * b * d / (n * b + d) ↔
      (∀ i j, key (i, j) = v i ∨ key (i, j) = -v i) ∧
      ∀ x : E, ∑ i, ⟪v i, x⟫_ℝ ^ 2 = (n / d) * ‖x‖ ^ 2) := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let n : ℝ := Fintype.card I
  let b : ℝ := Fintype.card J
  let t := d + n * b
  have hdN : 0 < Module.finrank ℝ E := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨v (Classical.choice inferInstance), fun h => by simpa [h] using hv (Classical.choice inferInstance)⟩
  have hd : 0 < d := Nat.cast_pos.mpr hdN
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hb : 0 < b := Nat.cast_pos.mpr Fintype.card_pos
  have ht : 0 < t := add_pos hd (mul_pos hn hb)
  have hmass : ∑ a : I × J, ‖key a‖ ^ 2 = n * b := by
    simp [hu, n, b, Fintype.card_prod]
  have hrewrite : d - d ^ 2 / t = n * b * d / (n * b + d) := by
    rw [add_comm (n * b) d]
    change d - d ^ 2 / t = n * b * d / t
    field_simp [ht.ne']
    dsimp [t]
    ring
  have hscore : (∑ i, score key Prod.fst i (v i)) ≤ d - ∑ l, 1 / eigenweight key l := by
    have h := sum_score_le key Prod.fst v univ
    simpa [omittedWeight, d] using h
  have hinv : d ^ 2 / t ≤ ∑ l, 1 / eigenweight key l := by
    have h := sq_sum_div_le_sum_sq_div univ (fun _ => (1 : ℝ))
      (g := eigenweight key) (fun l _ => eigenweight_positive key l)
    simpa [d, t, hmass, sum_eigenweight] using h
  constructor
  · rw [← hrewrite]
    exact hscore.trans (sub_le_sub_left hinv _)
  · constructor
    · intro he
      rw [← hrewrite] at he
      have hinvEq : ∑ l, 1 / eigenweight key l = d ^ 2 / t := by
        rw [he] at hscore
        linarith only [hinv, hscore]
      have heigen := eigenweight_constant_of_inverse_sum key hd (by simpa [t, d, hmass] using hinvEq)
      have htotal (x : E) : ‖x‖ ^ 2 + totalEnergy key x = (t / d) * ‖x‖ ^ 2 := by
        rw [totalEnergy, ← weighted_energy key x]
        simp_rw [heigen, hmass]
        rw [← mul_sum, sum_basis_sq]
      have hscoreEq (i : I) : score key Prod.fst i (v i) = localEnergy key i (v i) / (t / d) := by
        rw [unit_score key i (v i) (hv i)]
        simpa [hv i] using congrArg (fun c : ℝ => localEnergy key i (v i) / c) (htotal (v i))
      simp_rw [hscoreEq, ← sum_div] at he
      have hlocsum : ∑ i, localEnergy key i (v i) = n * b := by
        rw [show d - d ^ 2 / t = (d * t - d ^ 2) / t by field_simp [ht.ne']] at he
        field_simp [hd.ne', ht.ne'] at he
        dsimp [t] at he
        nlinarith only [he]
      have hlocal (i : I) : localEnergy key i (v i) = b := by
        apply (sum_eq_sum_iff_of_le (s := univ) fun j _ => localEnergy_le key hu j (v j) (hv j)).mp
        · simp [hlocsum, n, b]
        · exact mem_univ i
      have halign (i j) := (localEnergy_eq_iff key hu i (v i) (hv i)).mp (hlocal i) j
      refine ⟨halign, fun x => ?_⟩
      have h := htotal x
      rw [aligned_totalEnergy key v halign] at h
      apply (mul_right_inj' hb.ne').mp
      change b * (∑ i, ⟪v i, x⟫_ℝ ^ 2) = b * (n / d * ‖x‖ ^ 2)
      rw [show t / d = 1 + b * (n / d) by dsimp [t]; field_simp [hd.ne']] at h
      linarith only [h]
    · rintro ⟨ha, htight⟩
      have h (i) : score key Prod.fst i (v i) = b / (1 + b * (n / d)) := by
        rw [unit_score key i (v i) (hv i), (localEnergy_eq_iff key hu i (v i) (hv i)).mpr (ha i),
          aligned_totalEnergy key v ha, htight]
        simp [hv i, b, n, d]
      simp_rw [h, sum_const, card_univ, nsmul_eq_mul]
      change n * (b / (1 + b * (n / d))) = n * b * d / (n * b + d)
      have hpos : 0 < 1 + b * (n / d) := by positivity
      field_simp [hd.ne', ht.ne', hpos.ne']
      ring


omit [FiniteDimensional ℝ E] [Nonempty I] in
private theorem block_cap (key : I × J → E) (v : I → E)
    (hu : ∀ a, ‖key a‖ = 1) (hv : ∀ i, ‖v i‖ = 1) :
    let n : ℝ := Fintype.card I
    let b : ℝ := Fintype.card J
    (∑ i, score key Prod.fst i (v i)) ≤ n * b / (1 + b) ∧
    ((∑ i, score key Prod.fst i (v i)) = n * b / (1 + b) ↔
      (∀ i j, key (i, j) = v i ∨ key (i, j) = -v i) ∧
      Pairwise fun i k => ⟪v i, v k⟫_ℝ = 0) := by
  dsimp only
  let n : ℝ := Fintype.card I
  let b : ℝ := Fintype.card J
  let x (i : I) := localEnergy key i (v i)
  let y (i : I) := totalEnergy key (v i)
  have hb : 0 < b := Nat.cast_pos.mpr Fintype.card_pos
  have hxnonneg (i) : 0 ≤ x i := sum_nonneg fun _ _ => sq_nonneg _
  have hxb (i) : x i ≤ b := localEnergy_le key hu i (v i) (hv i)
  have hxy (i) : x i ≤ y i := by
    dsimp only [y, totalEnergy]
    rw [Fintype.sum_prod_type]
    exact single_le_sum
      (f := fun k : I => ∑ j : J, ⟪key (k, j), v i⟫_ℝ ^ 2)
      (fun k _ => sum_nonneg (fun j _ => sq_nonneg _)) (mem_univ i)
  have hrow (i) : score key Prod.fst i (v i) ≤ b / (1 + b) := by
    rw [unit_score key i (v i) (hv i)]
    change x i / (1 + y i) ≤ b / (1 + b)
    have h1 : x i / (1 + y i) ≤ x i / (1 + x i) :=
      div_le_div_of_nonneg_left (hxnonneg i) (by linarith only [hxnonneg i])
        (add_le_add_right (hxy i) 1)
    apply h1.trans
    apply (div_le_div_iff₀ (show 0 < 1 + x i by linarith only [hxnonneg i])
      (show 0 < 1 + b by linarith only [hb])).mpr
    linarith only [hxb i]
  have hsum : (∑ _ : I, b / (1 + b)) = n * b / (1 + b) := by simp [n, mul_div_assoc]
  rw [← hsum]
  refine ⟨sum_le_sum fun i _ => hrow i, ?_⟩
  rw [sum_eq_sum_iff_of_le (fun i _ => hrow i)]
  simp only [mem_univ, forall_true_left]
  constructor
  · intro hall
    have hxyEq (i) : x i = b ∧ y i = b := by
      have h := hall i
      rw [unit_score key i (v i) (hv i)] at h
      change x i / (1 + y i) = b / (1 + b) at h
      have hy : 0 ≤ y i := (hxnonneg i).trans (hxy i)
      have hmul := (div_eq_div_iff (show 1 + y i ≠ 0 by positivity)
        (show 1 + b ≠ 0 by positivity)).mp h
      have hxbEq : x i = b := by
        nlinarith only [hmul, hxb i, mul_nonneg hb.le (sub_nonneg.mpr (hxy i))]
      rw [hxbEq] at hmul
      exact ⟨hxbEq, (add_left_cancel ((mul_right_inj' hb.ne').mp hmul)).symm⟩
    have halign (i j) := (localEnergy_eq_iff key hu i (v i) (hv i)).mp (hxyEq i).1 j
    refine ⟨halign, fun i k hik => ?_⟩
    have h := (hxyEq k).2
    change totalEnergy key (v k) = b at h
    rw [aligned_totalEnergy key v halign] at h
    have hOne : ∑ i, ⟪v i, v k⟫_ℝ ^ 2 = 1 := by
      apply (mul_right_inj' hb.ne').mp
      simpa [b] using h
    have hself : ⟪v k, v k⟫_ℝ ^ 2 = 1 := by simp [hv k]
    have hErase := sum_erase_add (s := univ) (fun i => ⟪v i, v k⟫_ℝ ^ 2) (mem_univ k)
    rw [hOne, hself] at hErase
    have hzero : (∑ i ∈ univ.erase k, ⟪v i, v k⟫_ℝ ^ 2) = 0 := by linarith only [hErase]
    exact ((sum_sq_eq_zero_iff _ _).mp hzero) i (mem_erase.mpr ⟨hik, mem_univ i⟩)
  · rintro ⟨halign, horth⟩ i
    have hOne : ∑ k, ⟪v k, v i⟫_ℝ ^ 2 = 1 := by
      rw [sum_eq_single i]
      · simp [hv i]
      · exact fun k _ hki => by simp [horth hki]
      · simp
    rw [unit_score key i (v i) (hv i), (localEnergy_eq_iff key hu i (v i) (hv i)).mpr (halign i),
      aligned_totalEnergy key v halign, hOne, mul_one]

/-- The full sum also has a bound from the number of blocks. Equality in the
dimension bound requires a tight frame of queries, and equality in the
block bound requires orthogonal queries. Both require alignment within each block. -/
theorem full_bound (key : I × J → E) (v : I → E)
    (hu : ∀ a, ‖key a‖ = 1) (hv : ∀ i, ‖v i‖ = 1) :
    let d : ℝ := Module.finrank ℝ E
    let n : ℝ := Fintype.card I
    let b : ℝ := Fintype.card J
    let total := ∑ i, score key Prod.fst i (v i)
    total ≤ min (n * b * d / (n * b + d)) (n * b / (1 + b)) ∧
    (total = n * b * d / (n * b + d) ↔
      (∀ i j, key (i, j) = v i ∨ key (i, j) = -v i) ∧
      ∀ x : E, ∑ i, ⟪v i, x⟫_ℝ ^ 2 = (n / d) * ‖x‖ ^ 2) ∧
    (total = n * b / (1 + b) ↔
      (∀ i j, key (i, j) = v i ∨ key (i, j) = -v i) ∧
      Pairwise fun i k => ⟪v i, v k⟫_ℝ = 0) := by
  exact ⟨le_min (dimension_bound key v hu hv).1 (block_cap key v hu hv).1,
    (dimension_bound key v hu hv).2, (block_cap key v hu hv).2⟩

omit [FiniteDimensional ℝ E] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] in
private theorem score_normalize (key : A → E) (owner : A → I) (i : I) (v : E) :
    score key owner i (NormedSpace.normalize v) = score key owner i v := by
  by_cases hv : v = 0
  · simp [hv]
  let c : ℝ := ‖v‖⁻¹
  have hc : c ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hv)
  have hs (x : A) : ⟪key x, c • v⟫_ℝ ^ 2 = c ^ 2 * ⟪key x, v⟫_ℝ ^ 2 := by
    rw [real_inner_smul_right, mul_pow]
  have hnum (x : A) :
      (if owner x = i then ⟪key x, c • v⟫_ℝ ^ 2 else 0) =
        c ^ 2 * (if owner x = i then ⟪key x, v⟫_ℝ ^ 2 else 0) := by
    split_ifs <;> simp [hs]
  have hn : ‖c • v‖ ^ 2 = c ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  change score key owner i (c • v) = score key owner i v
  unfold score
  simp_rw [hnum]
  simp only [hs, hn, ← mul_sum, ← mul_add]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hc)

omit [Nonempty I] [Nonempty J] in
/-- Selected blocks with scores above one half are constrained both by the
retained-key bound and by the bound for the selected keys alone. -/
theorem majority_count (key : I × J → E) (v : I → E)
    (hu : ∀ a, ‖key a‖ = 1) (s : Finset I)
    (hs : s.Nonempty) (hscore : ∀ i ∈ s, 1 / 2 < score key Prod.fst i (v i)) :
    let d : ℝ := Module.finrank ℝ E
    let n : ℝ := Fintype.card I
    let b : ℝ := Fintype.card J
    (s.card : ℝ) / 2 < d -
      (d - 1 + Real.sqrt (1 + (Fintype.card I - s.card : ℕ) * b)) ^ 2 / (d + n * b) ∧
    (s.card : ℝ) * b < d * (2 * b - 1) ∧ 1 < b := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let n : ℝ := Fintype.card I
  let b : ℝ := Fintype.card J
  let r : ℝ := s.card
  have hr : 0 < r := Nat.cast_pos.mpr hs.card_pos
  let : Nonempty J := by
    by_contra hJ
    have : IsEmpty J := not_nonempty_iff.mp hJ
    have h := hscore hs.choose hs.choose_spec
    norm_num [score] at h
  have hv (i : I) (hi : i ∈ s) : v i ≠ 0 := by
    intro hz
    have h := hscore i hi
    norm_num [score, hz] at h
  have hb : 0 < b := Nat.cast_pos.mpr Fintype.card_pos
  have hfilter : (univ : Finset (I × J)).filter (fun a => a.1 ∉ s) =
      sᶜ ×ˢ (univ : Finset J) := by ext; simp
  have hretained := retained_bound key Prod.fst v s
  have hstrict : r / 2 < ∑ i ∈ s, score key Prod.fst i (v i) := by
    have h := sum_lt_sum_of_nonempty hs hscore
    simpa [r, div_eq_mul_inv, nsmul_eq_mul] using h
  refine ⟨hstrict.trans_le (by
    simpa [d, n, b, hfilter, hu, Fintype.card_prod, card_compl] using hretained), ?_⟩
  let K := {i : I // i ∈ s}
  let : Nonempty K := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  let k : K × J → E := fun a => key (a.1, a.2)
  let w : K → E := fun i => NormedSpace.normalize (v i)
  have hk : ∀ a, ‖k a‖ = 1 := fun a => hu _
  have hw : ∀ i, ‖w i‖ = 1 := fun i => NormedSpace.norm_normalize (hv i.1 i.2)
  have hcard : Fintype.card K = s.card := by simp [K]
  have hmono (i : K) : score key Prod.fst i.1 (v i.1) ≤ score k Prod.fst i (w i) := by
    rw [← score_normalize key Prod.fst i.1 (v i.1)]
    change score key Prod.fst i.1 (w i) ≤ score k Prod.fst i (w i)
    rw [unit_score key i.1 (w i) (hw i), unit_score k i (w i) (hw i)]
    have hnum : localEnergy k i (w i) = localEnergy key i.1 (w i) := rfl
    rw [hnum]
    have hrestrict : totalEnergy k (w i) ≤ totalEnergy key (w i) := by
      simp only [totalEnergy, Fintype.sum_prod_type, k]
      change (∑ j ∈ s.attach, ∑ l : J, ⟪key (j.1, l), w i⟫_ℝ ^ 2) ≤ _
      rw [sum_attach s (fun j => ∑ l : J, ⟪key (j, l), w i⟫_ℝ ^ 2)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun j _ _ =>
        sum_nonneg fun _ _ => sq_nonneg _)
    apply div_le_div_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _) (by
      dsimp [totalEnergy]
      exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => sq_nonneg _))
    exact add_le_add_right hrestrict 1
  have hsubset : ∑ i ∈ s, score key Prod.fst i (v i) ≤ ∑ i : K, score k Prod.fst i (w i) := by
    rw [← sum_attach s (fun j => score key Prod.fst j (v j))]
    exact sum_le_sum fun i _ => hmono i
  have hdimb := (dimension_bound k w hk hw).1
  rw [hcard] at hdimb
  change (∑ i : K, score k Prod.fst i (w i)) ≤ r * b * d / (r * b + d) at hdimb
  have hd : 0 ≤ d := by positivity
  have hden : 0 < r * b + d := add_pos_of_pos_of_nonneg (mul_pos hr hb) hd
  have hcomp := (lt_div_iff₀ hden).mp ((hstrict.trans_le hsubset).trans_le hdimb)
  have hcancel : r * (r * b + d) < r * (2 * b * d) := by nlinarith only [hcomp]
  have hc := (mul_lt_mul_iff_right₀ hr).mp (by simpa [mul_comm r] using hcancel)
  refine ⟨by linarith only [hc], ?_⟩
  have hi := (block_cap k w hk hw).1
  rw [hcard] at hi
  change (∑ i : K, score k Prod.fst i (w i)) ≤ r * b / (1 + b) at hi
  have hcomp := (lt_div_iff₀ (show 0 < 1 + b by linarith only [hb])).mp
    ((hstrict.trans_le hsubset).trans_le hi)
  have hc : r * 1 < r * b := by nlinarith only [hcomp]
  exact (mul_lt_mul_iff_right₀ hr).mp (by simpa [mul_comm r] using hc)

end D5.S3.QuantumBounds.Designs.RetainedBlockLeverage
