/- GID: D5/S3/Combinatorics/Graph/Eulerian/ArborescenceVarianceRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Eulerian/ArborescenceVarianceRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Probability.Moments.SubGaussian]
   utility: kind=numeric-reduction; basis=refutes=gid:D5/S3/Combinatorics/Graph/Eulerian/ArborescenceVarianceRefutation.claim; result=D5/S3/Combinatorics/Graph/Eulerian/ArborescenceVarianceRefutation.result; claim=D5/S3/Combinatorics/Graph/Eulerian/ArborescenceVarianceRefutation.claim
   digest: A cofinal family of Eulerian bipartite orientations refutes the joint variance rate. -/

import D5.S3.Combinatorics.Graph.Eulerian.BipartiteArborescence
import Mathlib.Probability.UniformOn
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Variance of the normalized inward arborescence count

The target is the second sentence of Question 3.4 of Pico Gilman, *Ratios of
Bounds on Arborescences*, arXiv:2612.00800v1, §3, printed p. 14:
“In particular, is the variance Θ(min(m,n)⁻¹)?”
The paper's notation allows arbitrary relative rates of growth of the two sizes.
https://arxiv.org/html/2612.00800v1#S3.Thmthm4

The law is uniform on labeled Eulerian orientations. Each count uses the fixed
left root labeled zero. The argument conditions independent balanced rows on
zero column sums and uses a cofinal family of even sample sizes divisible by
the number of balanced row types.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Eulerian.ArborescenceVarianceRefutation

open Matrix MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Matrix ENNReal Topology
open D5.S3.Combinatorics.Graph.Eulerian.BipartiteArborescence

noncomputable section

open scoped Classical in
private theorem card_collision {W S : Type*} [Fintype W] [Fintype S]
    (code : W → S) :
    (Fintype.card W : ℝ)^2 ≤ (Fintype.card S : ℝ) *
      Nat.card {p : W × W // code p.1 = code p.2} := by
  classical
  let fiber : S → Finset W := fun s => univ.filter (fun w => code w = s)
  have hsum : ∑ s, (fiber s).card = Fintype.card W := by
    symm
    exact card_eq_sum_card_fiberwise (f := code) (fun _ _ => mem_univ _)
  let pairs : Finset (W × W) := univ.filter (fun p => code p.1 = code p.2)
  have hpairs : pairs.card = Nat.card {p : W × W // code p.1 = code p.2} := by
    rw [← Fintype.card_coe pairs, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun p => by simp [pairs]))
  have hsplit : ∑ s, (fiber s).card ^ 2 = pairs.card := by
    rw [card_eq_sum_card_fiberwise (f := fun p : W × W => code p.1)
      (t := univ) (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro s _
    have h : pairs.filter (fun p => code p.1 = s) = fiber s ×ˢ fiber s := by
      ext p
      simp only [pairs, fiber, mem_filter, mem_univ, true_and, mem_product]
      exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₂, h₁.symm.trans h₂⟩,
        fun ⟨h₁, h₂⟩ => ⟨h₁.trans h₂.symm, h₁⟩⟩
    rw [h, card_product, pow_two]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : S => (1 : ℝ))
    (fun s => ((fiber s).card : ℝ))
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  have hsq : (∑ s, ((fiber s).card : ℝ)^2) = (pairs.card : ℝ) := by
    exact_mod_cast hsplit
  rw [← Nat.cast_sum, hsum, hsq, hpairs] at h
  exact h

/-- All words with zero sum in every column. -/
private def zeroColumns {A J : Type*} (row : A → J → ℤ) (n : ℕ) :
    Set (Fin n → A) := {w | ∀ j, (∑ i, row (w i) j) = 0}

/-- A symmetric finite row law has a polynomial probability of zero column sums. -/
private theorem uniform_zeroColumns_lower {A J : Type*} [Fintype A] [Nonempty A] [Fintype J]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (row : A → J → ℤ) (negate : A ≃ A) (hneg : ∀ a j, row (negate a) j = -row a j)
    (hbounded : ∀ a j, -1 ≤ row a j ∧ row a j ≤ 1) (k : ℕ) :
    1 / (2 * (k : ℝ) + 1) ^ Fintype.card J ≤
      (uniformOn Set.univ).real (zeroColumns row (k + k)) := by
  classical
  let W := Fin k → A
  let total (w : W) (j : J) : ℤ := ∑ i, row (w i) j
  have hlo (w : W) (j : J) : -(k : ℤ) ≤ total w j := by
    simpa [total] using
      (Finset.sum_le_sum fun (i : Fin k) (_ : i ∈ univ) => (hbounded (w i) j).1)
  have hhi (w : W) (j : J) : total w j ≤ (k : ℤ) := by
    simpa [total] using
      (Finset.sum_le_sum fun (i : Fin k) (_ : i ∈ univ) => (hbounded (w i) j).2)
  let code (w : W) (j : J) : Fin (2*k+1) :=
    ⟨(total w j + k).toNat, by
      have h₁ := hlo w j
      have h₂ := hhi w j
      omega⟩
  have hcode (a b : W) : code a = code b ↔ ∀ j, total a j = total b j := by
    constructor
    · intro hab j
      have h := congrArg (fun (v : J → Fin (2*k+1)) => (v j).val) hab
      change (total a j + k).toNat = (total b j + k).toNat at h
      have h₁ := hlo a j
      have h₂ := hlo b j
      omega
    · intro h
      funext j
      apply Fin.ext
      exact congrArg (fun z : ℤ => (z + k).toNat) (h j)
  let split : (Fin (k+k) → A) ≃ W × W :=
    { toFun := fun w => (fun i => w (Fin.castAdd k i), fun i => negate.symm (w (Fin.natAdd k i)))
      invFun := fun p => Fin.append p.1 (fun i => negate (p.2 i))
      left_inv := by
        intro w
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp
        · simpa only [Equiv.apply_symm_apply] using
            (Fin.append_right (fun i => w (Fin.castAdd k i))
              (fun i => w (Fin.natAdd k i)) j)
      right_inv := by
        intro p
        apply Prod.ext
        · funext i; simp
        · funext i
          change negate.symm (Fin.append p.1 (fun i => negate (p.2 i)) (Fin.natAdd k i)) = _
          rw [Fin.append_right, Equiv.symm_apply_apply] }
  have hsplit (w : Fin (k+k) → A) :
      w ∈ zeroColumns row (k+k) ↔ code (split w).1 = code (split w).2 := by
    rw [hcode]
    have hright (j : J) : total (split w).2 j = -∑ i : Fin k, row (w (Fin.natAdd k i)) j := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      change row (negate.symm (w (Fin.natAdd k i))) j = _
      have h := hneg (negate.symm (w (Fin.natAdd k i))) j
      rw [Equiv.apply_symm_apply] at h
      omega
    simp only [zeroColumns, Set.mem_ofPred_eq, Fin.sum_univ_add, hright]
    exact forall_congr' (fun j => by change total (split w).1 j + _ = 0 ↔ _; omega)
  let E := zeroColumns row (k+k)
  let event := (univ : Finset (Fin (k+k) → A)).filter (· ∈ E)
  have hevent : (event : Set (Fin (k+k) → A)) = E := by ext; simp [event]
  have heventCard : event.card = Nat.card {w // w ∈ E} := by
    rw [← Fintype.card_coe event, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun w => by simp [event]))
  have hcard : Nat.card {w // w ∈ E} =
      Nat.card {p : W × W // code p.1 = code p.2} :=
    Nat.card_congr (split.subtypeEquiv fun w => hsplit w)
  have hwords : Fintype.card (Fin (k+k) → A) = Fintype.card W ^ 2 := by
    simpa only [Fintype.card_prod, pow_two] using Fintype.card_congr split
  have h := card_collision code
  rw [← hcard, ← heventCard] at h
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
  have h' : (Fintype.card (Fin (k+k) → A) : ℝ) ≤
      (2 * (k : ℝ) + 1) ^ Fintype.card J * (event.card : ℝ) := by
    simpa only [hwords, W, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using h
  change _ ≤ (uniformOn Set.univ).real E
  rw [← hevent, Measure.real_def, uniformOn_univ, Measure.count_apply_finset,
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hn : (0 : ℝ) < Fintype.card (Fin (k+k) → A) := by
    exact_mod_cast (Fintype.card_pos (α := Fin (k+k) → A))
  have hd : (0 : ℝ) < (2 * (k : ℝ) + 1) ^ Fintype.card J := by positivity
  apply (le_div_iff₀ hn).2
  rw [div_mul_eq_mul_div, one_mul]
  exact (div_le_iff₀ hd).2 (by simpa only [mul_comm (event.card : ℝ)] using h')

end

noncomputable section

variable {A J : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
  [MeasurableSingletonClass A]

/-- Coordinatewise empirical means for a finite row sample. -/
private def empirical (feature : J → A → ℝ) (n : ℕ) (w : Fin n → A) (j : J) : ℝ :=
  (∑ i, feature j (w i)) / n

/-- Means under the uniform distribution on the row types. -/
private def center (feature : J → A → ℝ) (j : J) : ℝ :=
  ∫ a, feature j a ∂(uniformOn Set.univ)

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem empirical_mem (f : A → ℝ) (hf : ∀ a, f a ∈ Set.Icc (-1) 1)
    (n : ℕ) (w : Fin n → A) :
    empirical (fun _ : Unit => f) n w () ∈ Set.Icc (-1) 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [empirical]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · apply (le_div_iff₀ hn').2
    simpa using (Finset.sum_le_sum fun (i : Fin n) (_ : i ∈ univ) => (hf (w i)).1)
  · apply (div_le_iff₀ hn').2
    simpa using (Finset.sum_le_sum fun (i : Fin n) (_ : i ∈ univ) => (hf (w i)).2)

private theorem empirical_upper (f : A → ℝ) (hf : ∀ a, f a ∈ Set.Icc (-1) 1)
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    (uniformOn Set.univ).real {w : Fin n → A |
      δ ≤ empirical (fun _ : Unit => f) n w () - center (fun _ : Unit => f) ()} ≤
      Real.exp (-((n : ℝ) * (δ ^ 2 / 2))) := by
  classical
  let μ : Measure A := uniformOn Set.univ
  let ν : Measure (Fin n → A) := Measure.pi fun _ => μ
  let X (i : Fin n) (w : Fin n → A) := f (w i)
  let c := center (fun _ : Unit => f) ()
  have hν : (uniformOn Set.univ : Measure (Fin n → A)) = ν := by
    simpa [ν, μ] using (uniformOn_pi (f := fun _ : Fin n => (Set.univ : Set A)))
  have hm (i : Fin n) : (∫ w, X i w ∂ν) = c := by
    have hp := measurePreserving_eval (fun _ : Fin n => μ) i
    change (∫ w, X i w ∂ν) = ∫ a, f a ∂μ
    rw [← hp.map_eq]
    exact (integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable f).aestronglyMeasurable).symm
  have hs (i : Fin n) : HasSubgaussianMGF (fun w => X i w - c) 1 ν := by
    have hi := hasSubgaussianMGF_of_mem_Icc (μ := ν)
      (X := X i) (measurable_of_countable (X i)).aemeasurable
      (ae_of_all _ fun w => hf (w i))
    rw [hm i] at hi
    have hc : (‖((1 : ℝ) - (-1))‖₊ / 2)^2 = (1 : NNReal) := by
      apply NNReal.eq
      norm_num [Real.norm_eq_abs, coe_nnnorm]
    simpa only [hc] using hi
  have hi : iIndepFun (fun i : Fin n => fun w : Fin n → A => X i w - c) ν :=
    iIndepFun_pi (X := fun _ : Fin n => fun a : A => f a - c)
      (fun _ => (measurable_of_countable _).aemeasurable)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi
    (s := univ) (c := fun _ => 1) (fun i _ => hs i)
    (ε := n * δ) (by positivity)
  suffices heq : {w : Fin n → A | δ ≤ empirical (fun _ : Unit => f) n w () - c} =
      {w : Fin n → A | (n : ℝ) * δ ≤ ∑ i, (X i w - c)} by
    rw [hν, ← show c = center (fun _ : Unit => f) () from rfl, heq]
    convert h using 2
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      NNReal.coe_natCast]
    field_simp
  ext w
  simp only [Set.mem_ofPred_eq, empirical, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, X]
  rw [le_sub_iff_add_le, le_div_iff₀ hn', le_sub_iff_add_le]
  ring_nf

private theorem empirical_abs (f : A → ℝ) (hf : ∀ a, f a ∈ Set.Icc (-1) 1)
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    (uniformOn Set.univ).real {w : Fin n → A |
      δ ≤ |empirical (fun _ : Unit => f) n w () - center (fun _ : Unit => f) ()|} ≤
      2 * Real.exp (-((n : ℝ) * (δ ^ 2 / 2))) := by
  let diff (w : Fin n → A) := empirical (fun _ : Unit => f) n w () -
    center (fun _ : Unit => f) ()
  let μ : Measure (Fin n → A) := uniformOn Set.univ
  have hset : {w | δ ≤ |diff w|} = {w | δ ≤ diff w} ∪ {w | δ ≤ -(diff w)} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_union, abs_eq_max_neg, le_max_iff]
  change μ.real {w | δ ≤ |diff w|} ≤ _
  rw [hset]
  have hneg : ∀ a, -f a ∈ Set.Icc (-1) 1 := fun a =>
    ⟨by simpa using neg_le_neg (hf a).2, by simpa using neg_le_neg (hf a).1⟩
  have hminus (w : Fin n → A) :
      empirical (fun (_ : Unit) a => -f a) n w () -
        center (fun (_ : Unit) a => -f a) () = -(diff w) := by
    simp only [empirical, center, diff, sum_neg_distrib, neg_div, integral_neg]
    ring
  calc
    _ ≤ μ.real {w | δ ≤ diff w} + μ.real {w | δ ≤ -(diff w)} :=
      measureReal_union_le _ _
    _ ≤ _ := by
      rw [two_mul]
      exact add_le_add (empirical_upper f hf hn hδ)
        (by simpa only [hminus] using empirical_upper (fun a => -f a) hneg hn hδ)

/-- Uniform product probability of a coordinatewise deviation. -/
private theorem empirical_bad_upper [Fintype J] (feature : J → A → ℝ)
    (hf : ∀ j a, feature j a ∈ Set.Icc (-1) 1)
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    (uniformOn Set.univ).real {w | ∃ j, δ ≤ |empirical feature n w j - center feature j|} ≤
      (Fintype.card J : ℝ) * (2 * Real.exp (-((n : ℝ) * (δ ^ 2 / 2)))) := by
  let bad (j : J) := {w | δ ≤ |empirical feature n w j - center feature j|}
  rw [show {w | ∃ j, δ ≤ |empirical feature n w j - center feature j|} = ⋃ j, bad j by
    ext w
    simp [bad]]
  calc
    _ ≤ ∑ j, (uniformOn Set.univ).real (bad j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : J, (2 * Real.exp (-((n : ℝ) * (δ ^ 2 / 2)))) :=
      sum_le_sum fun j _ => empirical_abs (feature j) (hf j) hn hδ
    _ = _ := by simp

/-- Upper bound on the bad set under the uniform conditional law. -/
private theorem conditional_bad_upper [Fintype J] (feature : J → A → ℝ)
    (hf : ∀ j a, feature j a ∈ Set.Icc (-1) 1)
    {n : ℕ} (hn : 0 < n) (E : Set (Fin n → A)) {p δ : ℝ}
    (hp : 0 < p) (hE : p ≤ (uniformOn Set.univ).real E) (hδ : 0 < δ) :
    (uniformOn E).real {w | ∃ j, δ ≤ |empirical feature n w j - center feature j|} ≤
      ((Fintype.card J : ℝ) * (2 * Real.exp (-((n : ℝ) * (δ ^ 2 / 2))))) / p := by
  let B := {w | ∃ j, δ ≤ |empirical feature n w j - center feature j|}
  let ν : Measure (Fin n → A) := uniformOn Set.univ
  have hmul : ν.real (E ∩ B) = (uniformOn E).real B * ν.real E := by
    have h := uniformOn_inter (t := E) (u := B) (Set.finite_univ (α := Fin n → A))
    simpa [ν, Measure.real_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal h
  apply (le_div_iff₀ hp).2
  calc
    _ ≤ (uniformOn E).real B * ν.real E :=
      mul_le_mul_of_nonneg_left hE measureReal_nonneg
    _ = ν.real (E ∩ B) := hmul.symm
    _ ≤ ν.real B := measureReal_mono Set.inter_subset_right
    _ ≤ _ := empirical_bad_upper feature hf hn hδ

private theorem variance_le_of_bad {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (c : ℝ) (B : Set Ω) (a C : ℝ)
    (hC : ∀ w, (X w - c)^2 ≤ C)
    (ha : ∀ w ∉ B, (X w - c)^2 ≤ a) (ha₀ : 0 ≤ a) :
    variance X μ ≤ a + C * μ.real B := by
  let Y (w : Ω) := (X w - c)^2
  have hY : Integrable Y μ := Integrable.of_mem_Icc 0 C
    (measurable_of_countable Y).aemeasurable (ae_of_all _ fun w => ⟨sq_nonneg _, hC w⟩)
  have hB : MeasurableSet B := B.to_countable.measurableSet
  have hbad : (∫ w in B, Y w ∂μ) ≤ μ.real B * C := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact integral_mono hY.integrableOn (integrable_const _) hC
  have hgood : (∫ w in Bᶜ, Y w ∂μ) ≤ μ.real Bᶜ * a := by
    rw [← smul_eq_mul, ← setIntegral_const]
    apply integral_mono_ae hY.integrableOn (integrable_const _)
    filter_upwards [ae_restrict_mem hB.compl] with w hw using ha w hw
  calc
    variance X μ = variance (fun w => X w - c) μ :=
      (variance_sub_const (measurable_of_countable X).aestronglyMeasurable c).symm
    _ ≤ ∫ w, Y w ∂μ :=
      variance_le_expectation_sq (measurable_of_countable _).aestronglyMeasurable
    _ = (∫ w in B, Y w ∂μ) + (∫ w in Bᶜ, Y w ∂μ) :=
      (integral_add_compl hB hY).symm
    _ ≤ μ.real B * C + μ.real Bᶜ * a := add_le_add hbad hgood
    _ ≤ a + C * μ.real B := by
      rw [mul_comm C, add_comm a]
      apply add_le_add_right
      have h := measureReal_mono (μ := μ) (Set.subset_univ Bᶜ)
      rw [probReal_univ] at h
      simpa using mul_le_mul_of_nonneg_right h ha₀

private theorem tendsto_even_poly_exp (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun k : ℕ => (2 * (k : ℝ) + 1)^d * Real.exp (-(↑(k+k) * b)))
      atTop (𝓝 0) := by
  have hcast : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlinear : Tendsto (fun k : ℕ => 2 * (k : ℝ) + 1) atTop atTop :=
    (hcast.const_mul_atTop (by norm_num : 0 < (2 : ℝ))).atTop_add tendsto_const_nhds
  have harg : Tendsto (fun k : ℕ => (2 * (k : ℝ) + 1) * b) atTop atTop :=
    hlinear.atTop_mul_const hb
  have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp harg
  have h := hcomp.const_mul (Real.exp b / b^d)
  rw [mul_zero] at h
  apply h.congr
  intro k
  dsimp only [Function.comp_apply]
  simp only [Nat.cast_add, mul_pow]
  rw [show -((2 * (k : ℝ) + 1) * b) = -(((k : ℝ) + k) * b) - b by ring,
    Real.exp_sub]
  have hb' : b^d ≠ 0 := pow_ne_zero _ hb.ne'
  have he : Real.exp b ≠ 0 := (Real.exp_pos _).ne'
  field_simp

variable {K : Type*} [Fintype J] [Fintype K]

/-- Every continuous statistic of bounded empirical features has vanishing conditional variance
for the symmetric zero-column model at fixed column and feature dimensions. -/
private theorem eventually_conditional_variance_le
    (row : A → K → ℤ) (negate : A ≃ A) (hneg : ∀ a j, row (negate a) j = -row a j)
    (hrow : ∀ a j, -1 ≤ row a j ∧ row a j ≤ 1)
    (feature : J → A → ℝ) (hf : ∀ j a, feature j a ∈ Set.Icc (-1) 1)
    (F : (J → ℝ) → ℝ) (hF : Continuous F)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, variance (fun w => F (empirical feature (k+k) w))
      (uniformOn (zeroColumns row (k+k))) ≤ ε := by
  classical
  let c := center feature
  let η := min 1 (ε / 2)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hηsq : η^2 ≤ ε / 2 := by
    have h₁ : η ≤ 1 := min_le_left _ _
    have h₂ : η ≤ ε / 2 := min_le_right _ _
    calc
      η^2 = η * η := pow_two _
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left h₁ hη.le
      _ ≤ _ := by simpa using h₂
  obtain ⟨δ, hδ, hlocal⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := c)) η hη
  let G (x : J → ℝ) := (F x - F c)^2
  have hG : Continuous G := (hF.sub continuous_const).pow 2
  let cube : Set (J → ℝ) := Set.univ.pi fun _ => Set.Icc (-1) 1
  have hcompact : IsCompact cube := isCompact_univ_pi fun _ => isCompact_Icc
  have hne : cube.Nonempty := ⟨fun _ => 0, fun _ _ => by norm_num⟩
  obtain ⟨maximizer, _, hmax⟩ := hcompact.exists_isMaxOn hne hG.continuousOn
  let C := G maximizer
  have hC : 0 ≤ C := sq_nonneg _
  have hsmall : ∀ᶠ k : ℕ in atTop,
      C * ((Fintype.card J : ℝ) * 2 *
        ((2 * (k : ℝ) + 1)^Fintype.card K * Real.exp (-(↑(k+k) * (δ^2 / 2))))) <
        ε / 2 := by
    have h := ((tendsto_even_poly_exp (Fintype.card K) (b := δ^2 / 2)
      (by positivity)).const_mul ((Fintype.card J : ℝ) * 2)).const_mul C
    simp only [mul_zero] at h
    exact h.eventually_lt_const (by positivity)
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with k hk hk₁
  let E := zeroColumns row (k+k)
  let μ : Measure (Fin (k+k) → A) := uniformOn E
  let p := 1 / (2 * (k : ℝ) + 1)^Fintype.card K
  have hp : 0 < p := by dsimp [p]; positivity
  have hE : p ≤ (uniformOn Set.univ).real E :=
    uniform_zeroColumns_lower row negate hneg hrow k
  have hEn : E.Nonempty := by
    by_contra! he
    simp [he] at hE
    exact hp.not_ge hE
  let : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn E.toFinite hEn
  let X (w : Fin (k+k) → A) := F (empirical feature (k+k) w)
  let B := {w | ∃ j, δ ≤ |empirical feature (k+k) w j - c j|}
  have hbound (w : Fin (k+k) → A) : (X w - F c)^2 ≤ C := by
    apply hmax
    intro j _
    exact empirical_mem (feature j) (hf j) _ _
  have hclose (w : Fin (k+k) → A) (hw : w ∉ B) : (X w - F c)^2 ≤ ε / 2 := by
    have hcoord (j : J) : |empirical feature (k+k) w j - c j| < δ := by
      exact lt_of_not_ge (fun h => hw ⟨j, h⟩)
    have hd : dist (empirical feature (k+k) w) c < δ := by
      rw [dist_eq_norm, pi_norm_lt_iff hδ]
      intro j
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using hcoord j
    have hlocal' : |X w - F c| < η := by
      simpa only [Real.dist_eq] using hlocal hd
    calc
      _ = |X w - F c|^2 := (sq_abs _).symm
      _ ≤ η^2 := pow_le_pow_left₀ (abs_nonneg _) hlocal'.le _
      _ ≤ ε / 2 := hηsq
  have htail := conditional_bad_upper feature hf (n := k+k) (by omega) E hp hE hδ
  change μ.real B ≤ _ at htail
  have htail' : C * μ.real B < ε / 2 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left htail hC)
    have heq : (Fintype.card J : ℝ) *
        (2 * Real.exp (-(↑(k+k) * (δ^2 / 2)))) / p =
        (Fintype.card J : ℝ) * 2 *
          ((2 * (k : ℝ) + 1)^Fintype.card K * Real.exp (-(↑(k+k) * (δ^2 / 2)))) := by
      dsimp only [p]
      rw [div_div_eq_mul_div, div_one]
      ring
    rwa [heq]
  have hv := variance_le_of_bad μ X (F c) B (ε / 2) C hbound hclose (by positivity)
  exact hv.trans (by linarith)

end

noncomputable section

/-- The sign attached to a bit, with `true` pointing from the row vertex to the column vertex. -/
private def sign (x : Bool) : ℤ := if x then 1 else -1

@[simp] private theorem sign_not (x : Bool) : sign (!x) = -sign x := by cases x <;> decide

/-- All balanced sign row types of width `m`, each represented by its bits. -/
private def BalancedRow (m : ℕ) := {x : Fin m → Bool // ∑ j, sign (x j) = 0}

instance (m : ℕ) : Fintype (BalancedRow m) := by
  unfold BalancedRow
  infer_instance

instance (m : ℕ) : MeasurableSpace (BalancedRow m) := ⊤

instance (m : ℕ) : MeasurableSingletonClass (BalancedRow m) := ⟨fun _ => trivial⟩

private def rowEntry {m : ℕ} (a : BalancedRow m) (j : Fin m) : ℤ := sign (a.val j)

private theorem rowEntry_sign {m : ℕ} (a : BalancedRow m) (j : Fin m) :
    rowEntry a j = 1 ∨ rowEntry a j = -1 := by
  unfold rowEntry
  cases a.val j <;> simp [sign]

private theorem balancedRow_nonempty {m : ℕ} (hm : Even m) : Nonempty (BalancedRow m) := by
  obtain ⟨k, rfl⟩ := hm
  refine ⟨⟨Fin.append (fun _ => true) (fun _ => false), ?_⟩⟩
  rw [Fin.sum_univ_add]
  simp_rw [Fin.append_left, Fin.append_right]
  simp [sign]

/-- Negating the signs is a permutation of the balanced row types. -/
private def negateRow (m : ℕ) : BalancedRow m ≃ BalancedRow m :=
  let f : BalancedRow m → BalancedRow m := fun a => ⟨fun j => !a.val j, by
    simp only [sign_not, sum_neg_distrib, a.property, neg_zero]⟩
  have hf : Function.Involutive f := fun a =>
    Subtype.ext (funext (fun j => Bool.not_not (a.val j)))
  { toFun := f, invFun := f, left_inv := hf, right_inv := hf }

@[simp] private theorem rowEntry_negate {m : ℕ} (a : BalancedRow m) (j : Fin m) :
    rowEntry (negateRow m a) j = -rowEntry a j := sign_not (a.val j)

/-- A labeled sampled word of balanced signs, written as a real matrix. -/
private def rowMatrix {m n : ℕ} (w : Fin n → BalancedRow m) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j => (rowEntry (w i) j : ℝ)

/-- The Gram determinant with the source normalization. -/
private def gramObservable (m n : ℕ) (w : Fin n → BalancedRow m) : ℝ :=
  (Matrix.det (1 + (((n : ℝ) * (m : ℝ))⁻¹) •
    ((rowMatrix w).transpose * rowMatrix w))) / 2

/-- The uniform law on labeled row words with every column balanced. -/
private def balancedLaw (m n : ℕ) : Measure (Fin n → BalancedRow m) :=
  uniformOn (zeroColumns (rowEntry (m := m)) n)

/-- Conditioning the independent uniform row law gives exactly `balancedLaw`. -/
private theorem balancedLaw_eq_cond_product (m n : ℕ) :
    balancedLaw m n = cond (Measure.pi fun _ : Fin n => uniformOn (Set.univ : Set (BalancedRow m)))
      (zeroColumns (rowEntry (m := m)) n) := by
  have hproduct : (uniformOn Set.univ : Measure (Fin n → BalancedRow m)) =
      Measure.pi fun _ : Fin n => uniformOn (Set.univ : Set (BalancedRow m)) := by
    simpa using (uniformOn_pi (f := fun _ : Fin n => (Set.univ : Set (BalancedRow m))))
  rw [← hproduct]
  let E := zeroColumns (rowEntry (m := m)) n
  change cond Measure.count E = cond (cond Measure.count Set.univ) E
  rw [cond_cond_eq_cond_inter (μ := Measure.count) MeasurableSet.univ
    E.to_countable.measurableSet, Set.univ_inter]

private theorem rowEntry_bounded {m : ℕ} (a : BalancedRow m) (j : Fin m) :
    -1 ≤ rowEntry a j ∧ rowEntry a j ≤ 1 := by
  rcases rowEntry_sign a j with h | h <;> simp [h]

/-- At `n = k + k`, conditioning has probability at least `1 / (2*k + 1)^m`. -/
private theorem balancedEvent_lower (m k : ℕ) (hm : Even m) :
    1 / (2 * (k : ℝ) + 1)^m ≤
      (uniformOn Set.univ).real (zeroColumns (rowEntry (m := m)) (k+k)) := by
  let := balancedRow_nonempty hm
  simpa only [Fintype.card_fin] using
    uniform_zeroColumns_lower rowEntry (negateRow m) rowEntry_negate rowEntry_bounded k

private def gramFeature (m : ℕ) (p : Fin m × Fin m) (a : BalancedRow m) : ℝ :=
  (rowEntry a p.1 : ℝ) * (rowEntry a p.2 : ℝ)

private theorem gramFeature_mem (m : ℕ) (p : Fin m × Fin m) (a : BalancedRow m) :
    gramFeature m p a ∈ Set.Icc (-1) 1 := by
  rcases rowEntry_sign a p.1 with h₁ | h₁ <;>
    rcases rowEntry_sign a p.2 with h₂ | h₂ <;> norm_num [gramFeature, h₁, h₂]

private def gramFunction (m : ℕ) (v : Fin m × Fin m → ℝ) : ℝ :=
  Matrix.det (1 + (m : ℝ)⁻¹ • Matrix.of (fun i j => v (i, j))) / 2

private theorem continuous_gramFunction (m : ℕ) : Continuous (gramFunction m) := by
  unfold gramFunction
  fun_prop

private theorem gram_empirical (m n : ℕ) (w : Fin n → BalancedRow m) :
    gramObservable m n w = gramFunction m (empirical (gramFeature m) n w) := by
  unfold gramObservable gramFunction
  congr 2
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.mul_apply,
    Matrix.of_apply, smul_eq_mul, rowMatrix, empirical, gramFeature, _root_.mul_inv_rev, div_eq_mul_inv]
  ring

private theorem eventually_gramVariance_le (m : ℕ) (hm : Even m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, variance (gramObservable m (k+k)) (balancedLaw m (k+k)) ≤ ε := by
  let := balancedRow_nonempty hm
  have h := eventually_conditional_variance_le rowEntry (negateRow m) rowEntry_negate
    rowEntry_bounded
    (gramFeature m) (gramFeature_mem m) (gramFunction m) (continuous_gramFunction m) hε
  simpa only [balancedLaw, show ∀ k, (fun w => gramFunction m (empirical (gramFeature m) (k+k) w)) =
      gramObservable m (k+k) from fun k => funext (gram_empirical m (k+k)) |>.symm] using h

/-- For each positive even width and any prescribed sample threshold, a positive even multiple
of the exact number of row types achieves the claimed variance bound. -/
private theorem exists_gramVariance_le (m : ℕ) (hm : Even m) (hm₀ : 0 < m) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ Even n ∧ Fintype.card (BalancedRow m) ∣ n ∧
      variance (gramObservable m n) (balancedLaw m n) ≤ 2 / (m : ℝ)^2 := by
  let := balancedRow_nonempty hm
  let D := Fintype.card (BalancedRow m)
  have hD : 0 < D := Fintype.card_pos
  have h := eventually_gramVariance_le m hm (ε := 2 / (m : ℝ)^2) (by positivity)
  obtain ⟨K, hK⟩ := eventually_atTop.mp h
  let q := max K (max N 1)
  let k := q * D
  have hqk : q ≤ k := Nat.le_mul_of_pos_right q hD
  have hqK : K ≤ q := le_max_left _ _
  have hqN : N ≤ q := (le_max_left _ _).trans (le_max_right _ _)
  have hq1 : 1 ≤ q := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨k+k, ?_, ?_, ⟨k, rfl⟩, ?_, hK k (hqK.trans hqk)⟩
  · omega
  · omega
  · exact dvd_add (dvd_mul_left D q) (dvd_mul_left D q)

/-- Labeled real sign matrices obeying the row and column constraints of an Eulerian orientation. -/
private def BalancedSignMatrix (m n : ℕ) :=
  { B : Matrix (Fin n) (Fin m) ℝ //
    (∀ i j, B i j = 1 ∨ B i j = -1) ∧
      (∀ i, (∑ j, B i j) = 0) ∧ (∀ j, (∑ i, B i j) = 0) }

/-- The conditional sample space and the labeled balanced sign matrices have exactly the same
outcomes, with the row sampling order preserved. -/
private def balancedWordEquiv (m n : ℕ) :
    {w : Fin n → BalancedRow m // w ∈ zeroColumns (rowEntry (m := m)) n} ≃
      BalancedSignMatrix m n := by
  classical
  have hentry (w : Fin n → BalancedRow m) (i : Fin n) (j : Fin m) :
      rowMatrix w i j = (rowEntry (w i) j : ℝ) := rfl
  have hbits (B : BalancedSignMatrix m n) (i : Fin n) (j : Fin m) :
      (sign (decide (B.val i j = 1)) : ℝ) = B.val i j := by
    rcases B.property.1 i j with h | h <;> norm_num [h, sign]
  let word (B : BalancedSignMatrix m n) : Fin n → BalancedRow m := fun i =>
    ⟨fun j => decide (B.val i j = 1), by
      exact_mod_cast (show (∑ j, (sign (decide (B.val i j = 1)) : ℝ)) = 0 by
        simp only [hbits, B.property.2.1 i])⟩
  refine
    { toFun := fun w => ⟨rowMatrix w.val, ?_, ?_, ?_⟩
      invFun := fun B => ⟨word B, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro i j
    rcases rowEntry_sign (w.val i) j with h | h <;> simp [hentry, h]
  · intro i
    simp only [hentry, ← Int.cast_sum]
    exact_mod_cast (w.val i).property
  · intro j
    simp only [hentry, ← Int.cast_sum]
    exact_mod_cast w.property j
  · intro j
    exact_mod_cast (show (∑ i, (sign (decide (B.val i j = 1)) : ℝ)) = 0 by
      simp only [hbits, B.property.2.2 j])
  · intro w
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext j
    change decide ((sign ((w.val i).val j) : ℝ) = 1) = (w.val i).val j
    cases (w.val i).val j <;> norm_num [sign]
  · intro B
    apply Subtype.ext
    ext i j
    exact hbits B i j

private theorem balancedLaw_isProbability (m k : ℕ) (hm : Even m) :
    IsProbabilityMeasure (balancedLaw m (k+k)) := by
  let E := zeroColumns (rowEntry (m := m)) (k+k)
  have hp := balancedEvent_lower m k hm
  have hE : E.Nonempty := by
    by_contra! h
    change _ ≤ (uniformOn Set.univ).real E at hp
    rw [h, measureReal_empty] at hp
    exact (not_le_of_gt (by positivity)) hp
  exact isProbabilityMeasure_uniformOn E.toFinite hE

end

noncomputable section

private abbrev EulerianOrientation (n m : ℕ) := {o : Orientation n m // IsEulerian o}

private abbrev RationalBalancedSigns (n m : ℕ) :=
  {B : Matrix (Fin n) (Fin m) ℚ // Balanced B}

private abbrev ColumnBalancedWords (m n : ℕ) :=
  {w : Fin n → BalancedRow m // w ∈ zeroColumns (rowEntry (m := m)) n}

instance (n m : ℕ) : MeasurableSpace (RationalBalancedSigns n m) := ⊤

instance (n m : ℕ) : MeasurableSingletonClass (RationalBalancedSigns n m) :=
  ⟨fun _ => trivial⟩

instance (m n : ℕ) : MeasurableSpace (BalancedSignMatrix m n) := ⊤

instance (m n : ℕ) : MeasurableSingletonClass (BalancedSignMatrix m n) :=
  ⟨fun _ => trivial⟩

/-- The pointwise rational-to-real cast is a bijection on balanced sign matrices. -/
private def balancedSignsCast (n m : ℕ) :
    RationalBalancedSigns n m ≃ BalancedSignMatrix m n := by
  classical
  let cast (B : Matrix (Fin n) (Fin m) ℚ) := B.map (Rat.castHom ℝ)
  have cast_balanced (B : RationalBalancedSigns n m) :
      (∀ i j, cast B.val i j = 1 ∨ cast B.val i j = -1) ∧
        (∀ i, ∑ j, cast B.val i j = 0) ∧
        (∀ j, ∑ i, cast B.val i j = 0) := by
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · rcases B.property.1 i j with h | h <;> simp [cast, h]
    · simpa [cast] using congrArg (fun q : ℚ => (q : ℝ)) (B.property.2.1 i)
    · simpa [cast] using congrArg (fun q : ℚ => (q : ℝ)) (B.property.2.2 j)
  let f : RationalBalancedSigns n m → BalancedSignMatrix m n :=
    fun B => ⟨cast B.val, cast_balanced B⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro B C h
    apply Subtype.ext
    ext i j
    apply (Rat.cast_injective (α := ℝ))
    exact congrArg (fun A : BalancedSignMatrix m n => A.val i j) h
  · intro B
    let A : Matrix (Fin n) (Fin m) ℚ := Matrix.of fun i j =>
      if B.val i j = 1 then 1 else -1
    have hA : cast A = B.val := by
      ext i j
      rcases B.property.1 i j with h | h <;> norm_num [cast, A, h]
    have hbalanced : Balanced A := by
      refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
      · by_cases h : B.val i j = 1 <;> simp [A, h]
      · apply (Rat.cast_injective (α := ℝ))
        simpa [cast, ← hA] using B.property.2.1 i
      · apply (Rat.cast_injective (α := ℝ))
        simpa [cast, ← hA] using B.property.2.2 j
    exact ⟨⟨A, hbalanced⟩, Subtype.ext hA⟩

/-- The composite uses the identical labeled rows and columns at each step. -/
private def eulerianWordEquiv (n m : ℕ) :
    EulerianOrientation n m ≃ ColumnBalancedWords m n :=
  (eulerianEquivBalanced n m).trans
    ((balancedSignsCast n m).trans (balancedWordEquiv m n).symm)

private theorem rowMatrix_eulerianWord {n m : ℕ} (o : EulerianOrientation n m) :
    rowMatrix (eulerianWordEquiv n m o).val = (signs o.val).map (Rat.castHom ℝ) := by
  let B := balancedSignsCast n m (eulerianEquivBalanced n m o)
  exact congrArg Subtype.val ((balancedWordEquiv m n).apply_symm_apply B)

/-- The uniform distribution on all labeled Eulerian orientations. -/
private def eulerianLaw (n m : ℕ) : Measure (EulerianOrientation n m) := uniformOn Set.univ

private theorem map_uniformOn_univ {α β : Type*} [Countable α] [Countable β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] {f : α → β}
    (hf : Function.Injective f) :
    Measure.map f (uniformOn Set.univ) = uniformOn (Set.range f) := by
  have hmeas : Measurable f := measurable_of_countable f
  ext s hs
  rw [Measure.map_apply hmeas hs, uniformOn, uniformOn,
    cond_apply MeasurableSet.univ, cond_apply (Set.range f).to_countable.measurableSet,
    Set.univ_inter, ← Set.image_univ (f := f), Measure.count_injective_image hf,
    Set.image_univ, Set.inter_comm, ← Set.image_preimage_eq_inter_range,
    Measure.count_injective_image hf]

private theorem uniform_equiv {α β : Type*} [Countable α] [Countable β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] (e : α ≃ β) :
    MeasurePreserving e (uniformOn Set.univ) (uniformOn Set.univ) := by
  refine ⟨measurable_of_countable _, ?_⟩
  rw [map_uniformOn_univ e.injective, e.surjective.range_eq]

instance (n m : ℕ) : Finite (RationalBalancedSigns n m) :=
  Finite.of_equiv (EulerianOrientation n m) (eulerianEquivBalanced n m)

instance (m n : ℕ) : Finite (BalancedSignMatrix m n) :=
  Finite.of_equiv (ColumnBalancedWords m n) (balancedWordEquiv m n)

/-- All three bijections preserve the uniform distribution on their labeled samples. -/
private theorem eulerianSigns_measurePreserving (n m : ℕ) :
    MeasurePreserving (eulerianEquivBalanced n m)
      (eulerianLaw n m) (uniformOn Set.univ) :=
  uniform_equiv _

private theorem balancedSignsCast_measurePreserving (n m : ℕ) :
    MeasurePreserving (balancedSignsCast n m)
      (uniformOn Set.univ) (uniformOn Set.univ) :=
  uniform_equiv _

private theorem balancedWord_measurePreserving (m n : ℕ) :
    MeasurePreserving (balancedWordEquiv m n).symm
      (uniformOn Set.univ) (uniformOn Set.univ) :=
  uniform_equiv _

/-- Forgetting the proof of column balance takes the uniform law on the finite
subtype to the conditional law on ambient row words. -/
private theorem columnWords_law (m n : ℕ) :
    Measure.map (Subtype.val : ColumnBalancedWords m n → Fin n → BalancedRow m)
      (uniformOn Set.univ) = balancedLaw m n := by
  rw [map_uniformOn_univ Subtype.val_injective, Subtype.range_coe, balancedLaw]

/-- Pushing the uniform Eulerian law to ordered balanced rows gives precisely the
conditioned independent row law. -/
private theorem eulerianWord_measurePreserving (n m : ℕ) :
    MeasurePreserving (fun o : EulerianOrientation n m => (eulerianWordEquiv n m o).val)
      (eulerianLaw n m) (balancedLaw m n) := by
  have hcoe : MeasurePreserving (Subtype.val : ColumnBalancedWords m n → Fin n → BalancedRow m)
      (uniformOn Set.univ) (balancedLaw m n) :=
    ⟨measurable_subtype_coe, columnWords_law m n⟩
  exact hcoe.comp ((balancedWord_measurePreserving m n).comp
    ((balancedSignsCast_measurePreserving n m).comp (eulerianSigns_measurePreserving n m)))

/-- The source law is a probability measure for every even pair, including the
positive even dimensions occurring in the claim. -/
private theorem eulerianLaw_isProbability (n m : ℕ) (hn : Even n) (hm : Even m) :
    IsProbabilityMeasure (eulerianLaw n m) := by
  obtain ⟨k, rfl⟩ := hn
  have h := eulerianWord_measurePreserving (k+k) m
  have hp := balancedLaw_isProbability m k hm
  constructor
  have heq := congrArg (fun μ : Measure (Fin (k+k) → BalancedRow m) => μ Set.univ) h.map_eq
  rw [Measure.map_apply h.measurable MeasurableSet.univ, Set.preimage_univ] at heq
  exact heq.trans hp.measure_univ

/-- Fixed-root inward spanning-tree count with the two normalizing powers in Question 3.4. -/
private def arborescenceObservable {n m : ℕ} (root : Fin n ⊕ Fin m)
    (o : EulerianOrientation n m) : ℝ :=
  (Fintype.card (InArborescence (arc o.val) root) : ℝ) *
    (2 / (m : ℝ)) ^ (n - 1) * (2 / (n : ℝ)) ^ (m - 1)

private theorem cast_normalizedGram {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℚ) :
    (((1 + ((m : ℚ) * n)⁻¹ • (Bᵀ * B)).det / 2 : ℚ) : ℝ) =
      (1 + ((n : ℝ) * m)⁻¹ •
        ((B.map (Rat.castHom ℝ))ᵀ * B.map (Rat.castHom ℝ))).det / 2 := by
  let f := Rat.castHom ℝ
  rw [Rat.cast_div, Rat.cast_det]
  change ((1 + ((m : ℚ) * n)⁻¹ • (Bᵀ * B)).map f).det / (2 : ℝ) = _
  rw [Matrix.map_add f f.map_add, Matrix.map_one f f.map_zero f.map_one,
    Matrix.map_smul' f _ _ f.map_mul, Matrix.map_mul (f := f), Matrix.transpose_map]
  change (1 + ((((m : ℚ) * n)⁻¹ : ℚ) : ℝ) •
    ((B.map f)ᵀ * B.map f)).det / 2 = _
  simp only [Rat.cast_inv, Rat.cast_mul, Rat.cast_natCast, mul_comm (m : ℝ) (n : ℝ), f]

/-- The graph random variable and the determinant agree on every matched outcome. -/
private theorem arborescence_eq_gram {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (root : Fin n ⊕ Fin m) (o : EulerianOrientation n m) :
    arborescenceObservable root o =
      gramObservable m n (eulerianWordEquiv n m o).val := by
  have h := normalized_inward_count o.val o.property root hn hm
  have hcast := (congrArg (fun q : ℚ => (q : ℝ)) h).trans (cast_normalizedGram (signs o.val))
  simpa only [arborescenceObservable, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat,
    Rat.cast_natCast, Rat.cast_pow, gramObservable, rowMatrix_eulerianWord] using hcast

private def arborescenceVariance {n m : ℕ} (root : Fin n ⊕ Fin m) : ℝ :=
  variance (arborescenceObservable root) (eulerianLaw n m)

private theorem arborescenceVariance_eq_gram {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (root : Fin n ⊕ Fin m) :
    arborescenceVariance root = variance (gramObservable m n) (balancedLaw m n) := by
  have h := (eulerianWord_measurePreserving n m).variance_fun_comp
    (f := gramObservable m n) (measurable_of_countable _).aemeasurable
  unfold arborescenceVariance
  rw [funext (arborescence_eq_gram hn hm root)]
  exact h

/-- The two-sided joint rate in Question 3.4, with label zero as the fixed left root. -/
def claim : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ,
    ∀ n m : ℕ, N ≤ n → N ≤ m → ∀ (hn : 0 < n), 0 < m → Even n → Even m →
      let v := arborescenceVariance (n := n) (m := m) (Sum.inl ⟨0, hn⟩)
      c / ((min m n : ℕ) : ℝ) ≤ v ∧ v ≤ C / ((min m n : ℕ) : ℝ)

/-- Along a cofinal family of even sizes, the variance falls below every proposed joint lower bound. -/
theorem result : ¬ claim := by
  rintro ⟨c, _, hc, _, N, hN⟩
  obtain ⟨q, hq⟩ := exists_nat_gt (2 / c)
  let r := max q (max N 1)
  let m := r+r
  have hrN : N ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have hr1 : 1 ≤ r := (le_max_right _ _).trans (le_max_right _ _)
  have hqr : q ≤ r := le_max_left _ _
  have hmN : N ≤ m := by dsimp [m]; omega
  have hm : 0 < m := by dsimp [m]; omega
  have hqm : (q : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (show q ≤ m by dsimp [m]; omega)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hstrict : 2 / (m : ℝ)^2 < c / (m : ℝ) := by
    apply (div_lt_div_iff₀ (sq_pos_of_pos hm') hm').2
    have hh : 2 < (m : ℝ) * c := (div_lt_iff₀ hc).1 (hq.trans_le hqm)
    nlinarith [mul_pos hm' (sub_pos.mpr hh)]
  obtain ⟨n, hmn, hn, hen, _, hupper⟩ := exists_gramVariance_le m ⟨r, rfl⟩ hm m
  have hlower := (hN n m (hmN.trans hmn) hmN hn hm hen ⟨r, rfl⟩).1
  rw [min_eq_left hmn, arborescenceVariance_eq_gram hn hm] at hlower
  exact hstrict.not_ge (hlower.trans hupper)

end

end D5.S3.Combinatorics.Graph.Eulerian.ArborescenceVarianceRefutation
