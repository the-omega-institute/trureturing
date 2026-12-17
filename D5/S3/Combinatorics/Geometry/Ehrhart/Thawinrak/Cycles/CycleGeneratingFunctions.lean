/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Cycles/CycleGeneratingFunctions
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Cycle Generating Functions for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Cycles.DemandAssembly
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Trunc

set_option autoImplicit false

namespace ThawinrakCycles

open PowerSeries Finset Equiv
open scoped BigOperators

/- Scratch adaptations of the expSeries lemmas in DoldExponentialIntegrality,
the linear ODE lemma in ParametricExponentialSquareCongruence, and the private
partition expansion in RiveraSignedPermutationRoots from dev. -/

private noncomputable abbrev formalExp (B : PowerSeries ℚ) : PowerSeries ℚ :=
  (exp ℚ).subst B
private theorem linear_ode_unique (F G H : PowerSeries ℚ)
    (h0 : coeff 0 F = coeff 0 G)
    (hF : PowerSeries.derivative (R := ℚ) F = H * F) (hG : PowerSeries.derivative (R := ℚ) G = H * G) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h0
    | succ n =>
      have hs : coeff n (H * F) = coeff n (H * G) := by
        rw [coeff_mul, coeff_mul]
        apply sum_congr rfl
        intro ij hij
        have hij' := Finset.mem_antidiagonal.mp hij
        rw [ih ij.2 (by omega)]
      have hf := congrArg (coeff n) hF
      have hg := congrArg (coeff n) hG
      rw [coeff_derivative] at hf hg
      have hnq : (n : ℚ) + 1 ≠ 0 := by positivity
      exact mul_right_cancel₀ hnq (hf.trans (hs.trans hg.symm))
private theorem expSeries_coeff (h : PowerSeries ℚ) (hh : constantCoeff h = 0) (n : ℕ) :
    coeff n ((PowerSeries.subst h (exp ℚ))) =
      ∑ j ∈ range (n + 1), coeff n (h ^ j) / (j.factorial : ℚ) := by
  classical
  rw [coeff_subst' (.of_constantCoeff_zero hh)]
  simp only [coeff_exp, smul_eq_mul]
  rw [finsum_eq_sum_of_support_subset]
  · apply sum_congr rfl
    intro j hj
    simp
    ring
  · intro j hj
    by_contra hjn
    have hlt : n < j := by simp only [mem_coe, mem_range] at hjn; omega
    have hz : coeff n (h ^ j) = 0 :=
      X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hh) j) n hlt
    exact hj (by simp [hz])

private theorem expSeries_constant {h : PowerSeries ℚ} (hh : constantCoeff h = 0) :
    constantCoeff ((PowerSeries.subst h (exp ℚ))) = 1 := by
  change MvPowerSeries.constantCoeff _ = _
  rw [constantCoeff_subst_of_constantCoeff_zero hh]
  simp

private theorem expSeries_derivative {h : PowerSeries ℚ} (hh : constantCoeff h = 0) :
    derivative ((PowerSeries.subst h (exp ℚ))) = (PowerSeries.subst h (exp ℚ)) * derivative h := by
  rw [derivative_subst (.of_constantCoeff_zero hh), derivative_exp]

private theorem first_order_unique {f g a : PowerSeries ℚ}
    (hf0 : constantCoeff f = 1) (hg0 : constantCoeff g = 1)
    (hf : derivative f = f * a) (hg : derivative g = g * a) : f = g := by
  apply linear_ode_unique f g a
  · simp [coeff_zero_eq_constantCoeff, hf0, hg0]
  · simpa [mul_comm] using hf
  · simpa [mul_comm] using hg

private theorem expSeries_add {f g : PowerSeries ℚ}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    (PowerSeries.subst (f + g) (exp ℚ)) = (PowerSeries.subst f (exp ℚ)) * (PowerSeries.subst g (exp ℚ)) := by
  apply first_order_unique (a := derivative f + derivative g)
  · apply expSeries_constant
    simp [hf, hg]
  · simp [expSeries_constant hf, expSeries_constant hg]
  · rw [expSeries_derivative (by simp [hf, hg]), map_add]
  · rw [Derivation.leibniz, expSeries_derivative hf, expSeries_derivative hg]
    simp only [smul_eq_mul]
    ring
private theorem coeff_exp_monomial {i : ℕ} (hi : i ≠ 0) (a : ℚ) (d : ℕ) :
    coeff d (formalExp (monomial i a)) =
      if i ∣ d then a ^ (d / i) / ((d / i).factorial : ℚ) else 0 := by
  have hs : HasSubst ((X : PowerSeries ℚ) ^ i) := .X_pow hi
  have hmono : (a • ((X : PowerSeries ℚ) ^ i)) = monomial i a := by
    ext n
    simp [coeff_monomial, coeff_X_pow]
  have hsubst : formalExp (monomial i a) =
      subst ((X : PowerSeries ℚ) ^ i) (rescale a (exp ℚ)) := by
    rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X' a) hs,
      subst_smul hs, subst_X hs, hmono]
  rw [hsubst, coeff_subst_X_pow hi, coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv, mul_comm]

private theorem coeff_exp_congr {B G : PowerSeries ℚ}
    (hB : constantCoeff B = 0) (hG : constantCoeff G = 0)
    (c : ℕ) (htr : trunc (c + 1) B = trunc (c + 1) G) :
    coeff c (formalExp B) = coeff c (formalExp G) := by
  simp only [formalExp, expSeries_coeff _ hB, expSeries_coeff _ hG]
  apply sum_congr rfl
  intro j _
  have h : trunc (c + 1) (B ^ j) = trunc (c + 1) (G ^ j) := by
    rw [← trunc_trunc_pow B, htr, trunc_trunc_pow]
  have hcoeff := congrArg (Polynomial.coeff · c) h
  simpa [coeff_trunc] using congrArg (· / (j.factorial : ℚ))
    (show coeff c (B ^ j) = coeff c (G ^ j) by simpa [coeff_trunc] using hcoeff)

private theorem exp_sum_monomial (a : ℕ → ℚ) (s : Finset ℕ)
    (hs : ∀ i ∈ s, i ≠ 0) :
    formalExp (∑ i ∈ s, monomial i (a i)) =
      ∏ i ∈ s, formalExp (monomial i (a i)) := by
  induction s using Finset.induction_on with
  | empty => simp [formalExp, subst_zero_eq_C_constantCoeff]
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, formalExp, expSeries_add]
    · exact congrArg (formalExp (monomial i (a i)) * ·)
        (ih (fun j hj => hs j (mem_insert_of_mem hj)))
    · rw [← coeff_zero_eq_constantCoeff, coeff_monomial]
      simp [Ne.symm (hs i (mem_insert_self i s))]
    · rw [← coeff_zero_eq_constantCoeff, map_sum]
      exact sum_eq_zero fun j hj => by simp [coeff_monomial, Ne.symm (hs j (mem_insert_of_mem hj))]

private noncomputable def partitionTerm {c : ℕ} (a : ℕ → ℚ) (p : Nat.Partition c) : ℚ :=
  ∏ i ∈ p.parts.toFinset, a i ^ p.parts.count i / ((p.parts.count i).factorial : ℚ)

private theorem partition_of_antidiag {c : ℕ} {l : ℕ →₀ ℕ}
    (hl : l ∈ (Icc 1 c).finsuppAntidiag c) (hd : ∀ i ∈ Icc 1 c, i ∣ l i) :
    ∃ p : Nat.Partition c, p.toFinsuppAntidiag = l := by
  obtain ⟨hsum, hs⟩ := mem_finsuppAntidiag.mp hl
  have hr (i : ℕ) (hi : l i / i ≠ 0) : i ∈ Icc 1 c :=
    hs (Finsupp.mem_support_iff.mpr (fun h => hi (by simp [h])))
  let f := Finsupp.onFinset (Icc 1 c) (fun i => l i / i) hr
  have hsub : f.support ⊆ Icc 1 c :=
    fun i hi => hr i (Finsupp.mem_support_iff.mp hi)
  have hf (i : ℕ) : f i * i = l i := by
    change l i / i * i = l i
    by_cases hi : i ∈ Icc 1 c
    · exact Nat.div_mul_cancel (hd i hi)
    · have hz := Finsupp.notMem_support_iff.mp (fun h => hi (hs h))
      simp [hz]
  refine ⟨⟨f.toMultiset, fun {i} hi => ?_, ?_⟩, Finsupp.ext fun i => ?_⟩
  · exact (mem_Icc.mp (hsub ((Finsupp.mem_toMultiset _ _).mp hi))).1
  · rw [Finsupp.sum_toMultiset, Finsupp.sum_of_support_subset _ hsub _ (by simp)]
    change (∑ i ∈ Icc 1 c, f i * i) = c
    simpa only [hf] using hsum
  · change f.toMultiset.count i * i = l i
    simpa only [Finsupp.count_toMultiset] using hf i

private theorem coeff_exp_partition (a : ℕ → ℚ) (ha : a 0 = 0) (c : ℕ) :
    coeff c (formalExp (PowerSeries.mk a)) = ∑ p : Nat.Partition c, partitionTerm a p := by
  classical
  let s := Icc 1 c
  let G := ∑ i ∈ s, monomial i (a i)
  have hG (j : ℕ) : coeff j G = if j ∈ s then a j else 0 := by
    simp [G, map_sum, coeff_monomial]
  have hs (i : ℕ) (hi : i ∈ s) : i ≠ 0 := by
    have := (mem_Icc.mp hi).1
    omega
  have hGc : constantCoeff G = 0 := by
    simp [← coeff_zero_eq_constantCoeff, hG, s]
  have htr : trunc (c + 1) (PowerSeries.mk a) = trunc (c + 1) G := by
    ext j
    rw [coeff_trunc, coeff_trunc, coeff_mk, hG]
    by_cases hj : j = 0
    · simp [hj, ha, s]
    · by_cases hjc : j < c + 1
      · have hjmem : j ∈ s := mem_Icc.mpr ⟨by omega, by omega⟩
        simp [hjc, hjmem]
      · simp [hjc]
  rw [coeff_exp_congr (by simpa) hGc c htr, show G = _ from rfl,
    exp_sum_monomial a s hs, coeff_prod]
  let good (l : ℕ →₀ ℕ) := ∀ i ∈ s, i ∣ l i
  let term (l : ℕ →₀ ℕ) := ∏ i ∈ s, a i ^ (l i / i) / ((l i / i).factorial : ℚ)
  calc
    _ = ∑ l ∈ (s.finsuppAntidiag c).filter good, term l := by
      rw [sum_filter]
      apply sum_congr rfl
      intro l _
      by_cases hl : good l
      · rw [ite_eq_left hl]
        exact prod_congr rfl fun i hi => by
          rw [coeff_exp_monomial (hs i hi), ite_eq_left (hl i hi)]
      · rw [ite_eq_right hl]
        dsimp [good] at hl
        push Not at hl
        obtain ⟨i, hi, hnd⟩ := hl
        exact prod_eq_zero hi (by rw [coeff_exp_monomial (hs i hi), ite_eq_right hnd])
    _ = _ := by
      symm
      refine sum_bij (fun p _ => p.toFinsuppAntidiag) ?_ ?_ ?_ ?_
      · intro p _
        exact mem_filter.mpr ⟨p.toFinsuppAntidiag_mem_finsuppAntidiag,
          fun i _ => dvd_mul_left i (p.parts.count i)⟩
      · intro p _ q _ h
        exact Nat.Partition.toFinsuppAntidiag_injective c h
      · intro l hl
        obtain ⟨p, hp⟩ := partition_of_antidiag (mem_filter.mp hl).1 (mem_filter.mp hl).2
        exact ⟨p, mem_univ _, hp⟩
      · intro p _
        have hp : p.parts.toFinset ⊆ s :=
          fun i hi => mem_Icc.mpr ⟨p.parts_pos (Multiset.mem_toFinset.mp hi),
            p.le_of_mem_parts (Multiset.mem_toFinset.mp hi)⟩
        unfold partitionTerm term
        rw [prod_subset hp (f := fun i => a i ^ p.parts.count i /
            ((p.parts.count i).factorial : ℚ)) (fun i _ hi => by
              simp [Multiset.count_eq_zero_of_notMem (fun h => hi (Multiset.mem_toFinset.mpr h))])]
        exact prod_congr rfl fun i hi => by
          change _ = a i ^ (p.parts.count i * i / i) / ((p.parts.count i * i / i).factorial : ℚ)
          rw [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (hs i hi))]

open Polynomial (evalRingHom)

private theorem partitionTerm_weight (f : ℕ → ℚ) {c : ℕ} (p : Nat.Partition c) :
    partitionTerm (fun i => f i / i) p =
      cycleWeight f p.parts / (((p.parts.prod *
        ∏ i ∈ p.parts.toFinset, (p.parts.count i).factorial) : ℕ) : ℚ) := by
  simp only [partitionTerm, cycleWeight, Nat.cast_mul, Nat.cast_prod,
    div_pow, Finset.prod_div_distrib, Finset.prod_multiset_map_count,
    Finset.prod_multiset_count p.parts, Nat.cast_pow, div_div, Finset.prod_mul_distrib]

private theorem eval_cycleWeight (w : ℚ) (f : ℕ → Polynomial ℚ) (m : Multiset ℕ) :
    (evalRingHom w) (cycleWeight f m) = cycleWeight (fun j => f j |>.eval w) m := by
  unfold cycleWeight
  rw [← Multiset.prod_hom _ (evalRingHom w), Multiset.map_map]
  rfl

/-- The all-size cycle index as a formal exponential, for arbitrary rational weights. -/
theorem weighted_cycle_index_egf (c : ℕ) (f : ℕ → ℚ) :
    (∑ σ : Equiv.Perm (Fin c), cycleWeight f (cycleLengths σ)) =
      (c.factorial : ℚ) * coeff c (formalExp (PowerSeries.mk fun i => f i / i)) := by
  classical
  have hw := congrArg (evalRingHom (0 : ℚ)) (weighted_cycle_index c (fun i => Polynomial.C (f i)))
  rw [coeff_exp_partition _ (by simp)]
  simp only [map_sum, map_mul, eval_cycleWeight, Polynomial.eval_C, Polynomial.coe_evalRingHom] at hw
  rw [hw, mul_eq_mul_left_iff]
  left
  apply sum_congr rfl
  intro p _
  rw [partitionTerm_weight, div_eq_mul_inv, mul_comm]
  rfl

/-- Lemma 5.2's exponential with v(w + … + w^r) as the weight of an r-cycle. -/
theorem auxiliary_cycle_egf (c v : ℕ) (w : ℚ) :
    (auxiliarySum c v).eval w =
      (c.factorial : ℚ) * coeff c (formalExp (PowerSeries.mk fun r =>
        ((v : ℚ) * ∑ j ∈ range r, w ^ (j + 1)) / r)) := by
  have h (r : ℕ) : (auxiliaryWeight v r).eval w = (v : ℚ) * ∑ j ∈ range r, w ^ (j + 1) := by
    change (evalRingHom w) (auxiliaryWeight v r) = _
    simp only [auxiliaryWeight, map_mul, map_sum, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
  change (evalRingHom w) (auxiliarySum c v) = _
  unfold auxiliarySum
  simp only [map_sum, eval_cycleWeight, h]
  exact weighted_cycle_index_egf _ _

/-- The all-size anchored identity against the exponential form (35)–(36) of T. -/
theorem principal_cycle_egf (r : ℕ) (w : ℚ) :
    (principalSum r).eval w =
      (r + 1 : ℚ) * w * (r.factorial : ℚ) *
        coeff r (formalExp (PowerSeries.mk fun k => (∑ j ∈ range (k + 1), w ^ j) / k)) := by
  unfold principalSum
  rw [anchored_weighted_sum]
  change (evalRingHom w) _ = _
  simp only [map_mul, map_sum, map_add,  map_natCast, map_one,
    eval_cycleWeight]
  have h (k : ℕ) : (geom k).eval w = ∑ j ∈ range (k + 1), w ^ j := by simp [geom]
  simp only [h, weighted_cycle_index_egf, mul_assoc, Polynomial.coe_evalRingHom, Polynomial.eval_X]

/-- Normalized factors in the source exponential forms (35), (36), and (48). -/
noncomputable def seriesFactor {P A : Type*} (r : P → ℕ) (k v : A → ℕ) (w : ℚ) :
    BlockLabel P A → ℚ
  | none => 1
  | some (.inl x) => w / (r x + 2) * coeff (r x) (formalExp (PowerSeries.mk fun i =>
      (∑ j ∈ range (i + 1), w ^ j) / i))
  | some (.inr a) => coeff (k a) (formalExp (PowerSeries.mk fun i =>
      ((v a : ℚ) * ∑ j ∈ range i, w ^ (j + 1)) / i))

private theorem blockWeight_egf {P A : Type*}
    (r : P → ℕ) (k v : A → ℕ) (ell : ℕ) (w : ℚ) (l : BlockLabel P A) :
    (∑ d : BlockPerm r k ell l, (blockWeight r k v ell l d).eval w) =
      ((blockSize r k ell l).factorial : ℚ) * seriesFactor r k v w l := by
  rcases l with _ | (x | a)
  · change (∑ _d : Equiv.Perm (Fin ell), (1 : Polynomial ℚ).eval w) = _
    simp [Fintype.card_perm, blockSize, seriesFactor]
  · change (∑ d : Anchored (r x),
      (Polynomial.evalRingHom w) (Polynomial.X * cycleWeight geom (remainingLengths d))) = _
    rw [← map_sum]
    change (principalSum (r x)).eval w = _
    rw [principal_cycle_egf]
    simp only [blockSize, seriesFactor, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hn₂ : (r x : ℚ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  · change (∑ d : Equiv.Perm (Fin (k a)),
      (Polynomial.evalRingHom w) (cycleWeight (auxiliaryWeight (v a)) (cycleLengths d))) = _
    rw [← map_sum]
    exact auxiliary_cycle_egf (k a) (v a) w

/-- Exact fixed-demand product for every rational evaluation of the statistic variable,
using the normalized factors in exponential form. -/
theorem assembledSum_egf {P A : Type*} [Fintype P] [DecidableEq P]
    [Fintype A] [DecidableEq A] (r : P → ℕ) (k v : A → ℕ) (ell n : ℕ)
    (hn : (∑ l, blockSize r k ell l) = n) (w : ℚ) :
    (assembledSum r k v ell n).eval w = (n.factorial : ℚ) * ∏ l, seriesFactor r k v w l := by
  change (Polynomial.evalRingHom w) (assembledSum r k v ell n) = _
  unfold assembledSum
  simp only [map_sum, map_prod]
  exact fixed_demand_weighted_product (blockSize r k ell) n hn (BlockPerm r k ell)
    (fun l d => (blockWeight r k v ell l d).eval w) (seriesFactor r k v w) (blockWeight_egf r k v ell w)

end ThawinrakCycles
