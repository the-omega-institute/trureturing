/- GID: D5/S3/Geometry/ProbabilityTransport/JointCircuitPacking
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointCircuitPacking
   mirror-E: none(waiver:noncomputational)
   anchors: []
   utility: none
   digest: Capped perturbations preserving two moments have an exact finite program on oriented triples. -/

import D5.S3.Quantum.Entanglement.AbsolutePPT.NonnegativeKernelCircuit
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Sort
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Finset
open scoped BigOperators Matrix

namespace CostTransport.JointCircuitPacking

variable {n : ℕ}

/-- The unnormalized ordered three-site direction centered at the middle site. -/
private def move (t : Fin n → ℝ) (i j k r : Fin n) : ℝ :=
  (if r = i then t j - t k else 0) +
  (if r = j then t k - t i else 0) +
  (if r = k then t i - t j else 0)

private theorem move_mass (t : Fin n → ℝ) (i j k : Fin n) :
    (∑ r, move t i j k r) = 0 := by
  simp [move, sum_add_distrib]

private theorem move_moment (t : Fin n → ℝ) (i j k : Fin n) :
    (∑ r, t r * move t i j k r) = 0 := by
  simp [move, mul_add, mul_ite, sum_add_distrib]
  ring

private theorem move_support (t : Fin n → ℝ) (ht : StrictMono t)
    {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    Function.support (move t i j k) = {i, j, k} := by
  ext r
  by_cases hri : r = i
  · subst r
    simp [move, hij.ne, (hij.trans hjk).ne, sub_ne_zero.mpr (ht hjk).ne]
  by_cases hrj : r = j
  · subst r
    simp [move, hij.ne', hjk.ne, sub_ne_zero.mpr (ht (hij.trans hjk)).ne']
  by_cases hrk : r = k
  · subst r
    simp [move, (hij.trans hjk).ne', hjk.ne', sub_ne_zero.mpr (ht hij).ne]
  simp [move, hri, hrj, hrk]

private theorem zero_of_supported_pair (t : Fin n → ℝ) (ht : StrictMono t)
    (u : Fin n → ℝ) {i k : Fin n} (hik : i ≠ k)
    (hs : ∀ r, r ≠ i → r ≠ k → u r = 0)
    (hm : (∑ r, u r) = 0) (htm : (∑ r, t r * u r) = 0) : u = 0 := by
  classical
  have mass : u i + u k = 0 := by
    rw [← sum_pair hik]
    rw [sum_subset (subset_univ _)]
    · exact hm
    · intro r _ hr
      have hn : r ≠ i ∧ r ≠ k := by simpa using hr
      exact hs r hn.1 hn.2
  have moment : t i * u i + t k * u k = 0 := by
    rw [← sum_pair (f := fun r => t r * u r) hik]
    rw [sum_subset (subset_univ _)]
    · exact htm
    · intro r _ hr
      have hn : r ≠ i ∧ r ≠ k := by simpa using hr
      rw [hs r hn.1 hn.2, mul_zero]
  have hprod : (t i - t k) * u i = 0 := by
    rw [sub_mul]
    linear_combination moment - t k * mass
  have hi := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (ht.injective.ne hik))
  have hk : u k = 0 := by linarith
  ext r
  change u r = 0
  by_cases hri : r = i
  · simpa [hri]
  by_cases hrk : r = k
  · simpa [hrk]
  exact hs r hri hrk


private theorem exists_supported_triple (t : Fin n → ℝ) (ht : StrictMono t)
    (u : Fin n → ℝ) (hu : u ≠ 0) (hm : (∑ r, u r) = 0)
    (htm : (∑ r, t r * u r) = 0) :
    ∃ i j k, i < j ∧ j < k ∧ u i ≠ 0 ∧ u j ≠ 0 ∧ u k ≠ 0 := by
  classical
  let sites := univ.filter (fun r => u r ≠ 0)
  have mem_sites (r : Fin n) : r ∈ sites ↔ u r ≠ 0 := by simp [sites]
  have hs : sites.Nonempty := by
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hu
    exact ⟨r, (mem_sites r).2 hr⟩
  let i := sites.min' hs
  let k := sites.max' hs
  have hi : i ∈ sites := min'_mem sites hs
  have hk : k ∈ sites := max'_mem sites hs
  have hlo {r : Fin n} (hr : r ∈ sites) : i ≤ r := min'_le sites r hr
  have hhi {r : Fin n} (hr : r ∈ sites) : r ≤ k := le_max' sites r hr
  have hik : i < k := by
    by_contra! hki
    have hs_eq {r : Fin n} (hr : r ∈ sites) : r = i := le_antisymm ((hhi hr).trans hki) (hlo hr)
    have hm_one : (∑ r, u r) = u i := by
      apply sum_eq_single i
      · intro r _ hri
        by_contra hne
        exact hri (hs_eq ((mem_sites r).2 hne))
      · simp
    exact (mem_sites i).1 hi (hm_one.symm.trans hm)
  have hj : ∃ j ∈ sites, i < j ∧ j < k := by
    by_contra! hj
    apply hu (zero_of_supported_pair t ht u hik.ne ?_ hm htm)
    intro r hri hrk
    by_contra hr
    have hmem := (mem_sites r).2 hr
    exact (not_le_of_gt (lt_of_le_of_ne (hhi hmem) hrk))
      (hj r hmem (lt_of_le_of_ne (hlo hmem) hri.symm))
  obtain ⟨j, hj, hij, hjk⟩ := hj
  exact ⟨i, j, k, hij, hjk, (mem_sites i).1 hi, (mem_sites j).1 hj, (mem_sites k).1 hk⟩

/-- Moment equations give the same direction through all three points. -/
private theorem minimal_supported_eq_move (t : Fin n → ℝ) (ht : StrictMono t)
    (u : Fin n → ℝ) (hu : u ≠ 0) (hm : (∑ r, u r) = 0)
    (htm : (∑ r, t r * u r) = 0)
    (minimal : ∀ v : Fin n → ℝ, (∑ r, v r) = 0 → (∑ r, t r * v r) = 0 →
      v ≠ 0 → Function.support v ⊆ Function.support u → Function.support v = Function.support u) :
    ∃ i j k, i < j ∧ j < k ∧ u j ≠ 0 ∧
      ∀ r, u r = (u j / (t k - t i)) * move t i j k r := by
  obtain ⟨i, j, k, hij, hjk, hi, hj, hk⟩ := exists_supported_triple t ht u hu hm htm
  have hik := hij.trans hjk
  have hti := sub_ne_zero.mpr (ht hik).ne'
  have heq := move_support t ht hij hjk
  have hj_support : j ∈ Function.support (move t i j k) := by simp [heq]
  have hmove : move t i j k ≠ 0 := by
    intro h
    rw [h] at hj_support
    exact hj_support rfl
  have hsupport : Function.support (move t i j k) ⊆ Function.support u := by
    intro r hr
    rw [heq] at hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact hk
  have hsup_u := (minimal _ (move_mass t i j k) (move_moment t i j k) hmove hsupport).symm
  let coeff := u j / (t k - t i)
  let residual (r : Fin n) := u r - coeff * move t i j k r
  have hrm : (∑ r, residual r) = 0 := by
    simp only [residual, sum_sub_distrib, ← mul_sum, hm, move_mass, mul_zero, sub_zero]
  have hrtm : (∑ r, t r * residual r) = 0 := by
    simp only [residual, mul_sub, mul_left_comm (t _) coeff, sum_sub_distrib, ← mul_sum,
      htm, move_moment, mul_zero, sub_zero]
  have hrj : residual j = 0 := by
    simp [residual, move, coeff, hij.ne', hjk.ne, hti]
  have hr : residual = 0 := by
    apply zero_of_supported_pair t ht residual hik.ne _ hrm hrtm
    intro r hri hrk
    by_cases hrj' : r = j
    · exact hrj' ▸ hrj
    have hrn : r ∉ Function.support (move t i j k) := by simp [heq, hri, hrj', hrk]
    have hrun : r ∉ Function.support u := by rw [hsup_u]; exact hrn
    rw [Function.notMem_support] at hrn hrun
    simp [residual, hrun, hrn]
  refine ⟨i, j, k, hij, hjk, hj, ?_⟩
  intro r
  exact sub_eq_zero.mp (congrFun hr r)


abbrev OrderedTriple (n : ℕ) :=
  {p : Fin n × Fin n × Fin n // p.1 < p.2.1 ∧ p.2.1 < p.2.2}

abbrev OrientedTriple (n : ℕ) := OrderedTriple n × Bool

/-- False places one unit at the middle site, and true reverses the transfer. -/
noncomputable def transfer (t : Fin n → ℝ) (s : OrientedTriple n) (r : Fin n) : ℝ :=
  let (i, j, k) := s.1.val
  (if s.2 then -move t i j k r else move t i j k r) / (t k - t i)

private theorem transfer_mass (t : Fin n → ℝ) (s : OrientedTriple n) :
    (∑ r, transfer t s r) = 0 := by
  obtain ⟨⟨⟨i, j, k⟩, h⟩, b⟩ := s
  cases b <;> simp [transfer, div_eq_mul_inv, ← sum_mul, move_mass, sum_neg_distrib]

private theorem transfer_moment (t : Fin n → ℝ) (s : OrientedTriple n) :
    (∑ r, t r * transfer t s r) = 0 := by
  obtain ⟨⟨⟨i, j, k⟩, h⟩, b⟩ := s
  cases b <;> simp [transfer, ← mul_assoc, div_eq_mul_inv, ← sum_mul, move_moment, sum_neg_distrib]

private theorem move_cost (t : Fin n → ℝ) (ht : StrictMono t)
    {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    (∑ r, |move t i j k r|) = 2 * (t k - t i) := by
  classical
  have hik := hij.trans hjk
  have hi : move t i j k i = t j - t k := by simp [move, hij.ne, hik.ne]
  have hj : move t i j k j = t k - t i := by simp [move, hij.ne', hjk.ne]
  have hk : move t i j k k = t i - t j := by simp [move, hik.ne', hjk.ne']
  have hsum :
      (∑ r ∈ ({i, j, k} : Finset (Fin n)), |move t i j k r|) = ∑ r, |move t i j k r| := by
    apply sum_subset (subset_univ _)
    intro r _ hr
    have hn : move t i j k r = 0 := by
      have hn : r ∉ Function.support (move t i j k) := by
        simpa [move_support t ht hij hjk] using hr
      exact Function.notMem_support.mp hn
    simp [hn]
  rw [← hsum]
  rw [sum_insert (by simp [hij.ne, hik.ne]), sum_pair hjk.ne, hi, hj, hk]
  rw [abs_of_neg (sub_neg.mpr (ht hjk)), abs_of_pos (sub_pos.mpr (ht hik)),
    abs_of_neg (sub_neg.mpr (ht hij))]
  ring

private theorem transfer_cost (t : Fin n → ℝ) (ht : StrictMono t) (s : OrientedTriple n) :
    (∑ r, |transfer t s r|) = 2 := by
  obtain ⟨⟨⟨i, j, k⟩, hij, hjk⟩, b⟩ := s
  have hspan : 0 < t k - t i := sub_pos.mpr (ht (hij.trans hjk))
  cases b <;> simp [transfer, abs_neg, abs_of_pos hspan, div_eq_mul_inv, ← sum_mul, move_cost t ht hij hjk, hspan.ne']

private theorem minimal_supported_eq_transfer (t : Fin n → ℝ) (ht : StrictMono t)
    (u : Fin n → ℝ) (hu : u ≠ 0) (hm : (∑ r, u r) = 0)
    (htm : (∑ r, t r * u r) = 0)
    (minimal : ∀ v : Fin n → ℝ, (∑ r, v r) = 0 → (∑ r, t r * v r) = 0 →
      v ≠ 0 → Function.support v ⊆ Function.support u → Function.support v = Function.support u) :
    ∃ s : OrientedTriple n, ∃ a > (0 : ℝ), ∀ r, u r = a * transfer t s r := by
  obtain ⟨i, j, k, hij, hjk, hj, heq⟩ := minimal_supported_eq_move t ht u hu hm htm minimal
  by_cases h : 0 < u j
  · refine ⟨(⟨(i, j, k), hij, hjk⟩, false), u j, h, ?_⟩
    intro r
    rw [heq r]
    simp [transfer, div_eq_mul_inv, mul_assoc, mul_comm ((t k - t i)⁻¹)]
  · have hneg : u j < 0 := lt_of_le_of_ne (le_of_not_gt h) hj
    refine ⟨(⟨(i, j, k), hij, hjk⟩, true), -u j, neg_pos.mpr hneg, ?_⟩
    intro r
    rw [heq r]
    simp [transfer, div_eq_mul_inv, mul_assoc, mul_comm ((t k - t i)⁻¹)]


private def momentMatrix (t : Fin n → ℝ) : Matrix (Fin 2) (Fin n) ℝ :=
  fun row i => if row = 0 then 1 else t i

private theorem in_kernel_iff (t u : Fin n → ℝ) :
    (momentMatrix t) *ᵥ u = 0 ↔ (∑ r, u r) = 0 ∧ (∑ r, t r * u r) = 0 := by
  constructor
  · intro h
    exact ⟨by simpa [Matrix.mulVec, dotProduct, momentMatrix] using congrFun h 0,
      by simpa [Matrix.mulVec, dotProduct, momentMatrix] using congrFun h 1⟩
  · intro ⟨hm, htm⟩
    ext row
    fin_cases row
    · simpa [Matrix.mulVec, dotProduct, momentMatrix] using hm
    · simpa [Matrix.mulVec, dotProduct, momentMatrix] using htm

private theorem sums_of_conformal {m : ℕ} (u : Fin n → ℝ) (c : Fin m → Fin n → ℝ)
    (hsum : (∑ j, c j) = u)
    (hsgn : ∀ j r, c j r = 0 ∨ SignType.sign (c j r) = SignType.sign (u r)) (r : Fin n) :
    (∑ j, |c j r|) = |u r| ∧ (∑ j, max 0 (-c j r)) = max 0 (-u r) := by
  have hs : (∑ j, c j r) = u r := by simpa only [sum_apply] using congrFun hsum r
  rcases lt_trichotomy (u r) 0 with hneg | hz | hpos
  · have hc (j : Fin m) : c j r ≤ 0 := by
      rcases hsgn j r with hz | hg
      · rw [hz]
      exact le_of_lt (sign_eq_neg_one_iff.mp (hg.trans (sign_neg hneg)))
    constructor
    · simp only [abs_of_nonpos (hc _), sum_neg_distrib, hs, abs_of_neg hneg]
    · simp only [max_eq_right (neg_nonneg.mpr (hc _)), sum_neg_distrib, hs,
        max_eq_right (neg_nonneg.mpr hneg.le)]
  · have hc (j : Fin m) : c j r = 0 := by
      rcases hsgn j r with hc | hg
      · exact hc
      · exact sign_eq_zero_iff.mp (by simpa [hz] using hg)
    simp [hc, hz]
  · have hc (j : Fin m) : 0 ≤ c j r := by
      rcases hsgn j r with hz | hg
      · rw [hz]
      exact le_of_lt (sign_eq_one_iff.mp (hg.trans (sign_pos hpos)))
    constructor
    · simp only [abs_of_nonneg (hc _), hs, abs_of_pos hpos]
    · simp [max_eq_left (neg_nonpos.mpr (hc _)), max_eq_left (neg_nonpos.mpr hpos.le)]

private theorem sum_grouped {m : ℕ} (s : Fin m → OrientedTriple n) (coeff : Fin m → ℝ)
    (f : OrientedTriple n → ℝ) :
    (∑ v, (∑ j with s j = v, coeff j) * f v) = ∑ j, coeff j * f (s j) := by
  simp only [sum_mul]
  calc
    (∑ v, ∑ j with s j = v, coeff j * f v) =
        ∑ v, ∑ j with s j = v, coeff j * f (s j) := by
      apply sum_congr rfl
      intro v _
      apply sum_congr rfl
      intro j hj
      rw [(mem_filter.mp hj).2]
    _ = _ := sum_fiberwise_of_maps_to (by simp) _


open D5.S3.Quantum.Entanglement.AbsolutePPT.NonnegativeKernelCircuit.OrderedField

private theorem packing_representation (t h u : Fin n → ℝ) (ht : StrictMono t)
    (hh : ∀ r, 0 ≤ h r) {rho : ℝ}
    (hm : (∑ r, u r) = 0) (htm : (∑ r, t r * u r) = 0)
    (hbase : ∀ r, 0 ≤ h r + u r) (hbudget : (∑ r, |u r|) ≤ rho) :
    ∃ lam : OrientedTriple n → ℝ,
      (∀ s, 0 ≤ lam s) ∧
      2 * (∑ s, lam s) ≤ rho ∧
      (∀ r, (∑ s, lam s * max 0 (-transfer t s r)) ≤ h r) ∧
      ∀ r, (∑ s, lam s * transfer t s r) = u r := by
  classical
  obtain ⟨m, c, hsum, _, _, _, hc⟩ :=
    signConformalGlobalKernelCircuitDecomposition (momentMatrix t) u ((in_kernel_iff t u).2 ⟨hm, htm⟩)
  have exists_transfer (j : Fin m) :
      ∃ s : OrientedTriple n, ∃ a > (0 : ℝ), ∀ r, c j r = a * transfer t s r := by
    obtain ⟨hne, hker, _, hmin⟩ := hc j
    obtain ⟨mass, moment⟩ := (in_kernel_iff t (c j)).1 hker
    exact minimal_supported_eq_transfer t ht (c j) hne mass moment
      (fun v hv htv => hmin v ((in_kernel_iff t v).2 ⟨hv, htv⟩))
  choose s a ha hrepr using exists_transfer
  let lam (v : OrientedTriple n) := ∑ j with s j = v, a j
  have su (r : Fin n) := sums_of_conformal u c hsum (fun j => (hc j).2.2.1) r
  refine ⟨lam, fun v => sum_nonneg (fun j _ => (ha j).le), ?_, ?_, ?_⟩
  · have hlas : (∑ v, lam v) = ∑ j, a j := by
      simpa [lam] using sum_grouped s a (fun _ => 1)
    calc
      2 * (∑ v, lam v) = ∑ j, a j * 2 := by rw [hlas, mul_comm (2 : ℝ), sum_mul]
      _ = ∑ j, ∑ r, |c j r| := by
        apply sum_congr rfl
        intro j _
        simp_rw [hrepr j, abs_mul, abs_of_pos (ha j), ← mul_sum, transfer_cost t ht]
      _ = ∑ r, ∑ j, |c j r| := sum_comm
      _ = ∑ r, |u r| := sum_congr rfl (fun r _ => (su r).1)
      _ ≤ rho := hbudget
  · intro r
    calc
      (∑ v, lam v * max 0 (-transfer t v r)) =
          ∑ j, a j * max 0 (-transfer t (s j) r) := sum_grouped s a _
      _ = ∑ j, max 0 (-c j r) := by
        apply sum_congr rfl
        intro j _
        rw [hrepr j, mul_max_of_nonneg _ _ (ha j).le, mul_zero, mul_neg]
      _ = max 0 (-u r) := (su r).2
      _ ≤ h r := max_le (hh r) (by linarith [hbase r])
  · intro r
    calc
      (∑ v, lam v * transfer t v r) = ∑ j, a j * transfer t (s j) r := sum_grouped s a _
      _ = ∑ j, c j r := sum_congr rfl (fun j _ => (hrepr j r).symm)
      _ = u r := by simpa only [sum_apply] using congrFun hsum r

/-- The attainable readout values with two conserved moments and baseline caps
equal the objective values of the finite linear program on oriented triples. -/
theorem attainable_iff_oriented_triples {t : Fin n → ℝ} (ht : StrictMono t)
    (h F : Fin n → ℝ) (hh : ∀ r, 0 ≤ h r) (rho y : ℝ) :
    (∃ u : Fin n → ℝ, (∑ r, u r) = 0 ∧ (∑ r, t r * u r) = 0 ∧
      (∀ r, 0 ≤ h r + u r) ∧ (∑ r, |u r|) ≤ rho ∧ (∑ r, F r * u r) = y) ↔
    (∃ lam : OrientedTriple n → ℝ, (∀ s, 0 ≤ lam s) ∧ 2 * (∑ s, lam s) ≤ rho ∧
      (∀ r, (∑ s, lam s * max 0 (-transfer t s r)) ≤ h r) ∧
      (∑ s, lam s * ∑ r, F r * transfer t s r) = y) := by
  classical
  constructor
  · intro ⟨u, hm, htm, hbase, hbudget, hpay⟩
    obtain ⟨lam, hl, hb, hrem, hx⟩ := packing_representation t h u ht hh hm htm hbase hbudget
    refine ⟨lam, hl, hb, hrem, ?_⟩
    simp_rw [mul_sum, mul_left_comm (lam _)]
    rw [sum_comm]
    simp_rw [← mul_sum, hx]
    exact hpay
  · intro ⟨lam, hl, hb, hrem, hpay⟩
    let u (r : Fin n) := ∑ s, lam s * transfer t s r
    refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [u]
      rw [sum_comm]
      simp [← mul_sum, transfer_mass]
    · dsimp [u]
      simp_rw [mul_sum, mul_left_comm (t _)]
      rw [sum_comm]
      simp [← mul_sum, transfer_moment]
    · intro r
      have hdebit : -u r ≤ ∑ s, lam s * max 0 (-transfer t s r) := by
        simp only [u, ← sum_neg_distrib, ← mul_neg]
        exact sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hl s))
      linarith [hdebit.trans (hrem r)]
    · calc
        (∑ r, |u r|) ≤ ∑ r, ∑ s, |lam s * transfer t s r| :=
          sum_le_sum (fun r _ => abs_sum_le_sum_abs _ _)
        _ = ∑ s, ∑ r, |lam s * transfer t s r| := sum_comm
        _ = 2 * (∑ s, lam s) := by
          simp_rw [abs_mul, abs_of_nonneg (hl _), ← mul_sum, transfer_cost t ht, ← sum_mul, mul_comm _ (2 : ℝ)]
        _ ≤ rho := hb
    · dsimp [u]
      simp_rw [mul_sum, mul_left_comm (F _)]
      rw [sum_comm]
      simpa only [← mul_sum] using hpay

end CostTransport.JointCircuitPacking
