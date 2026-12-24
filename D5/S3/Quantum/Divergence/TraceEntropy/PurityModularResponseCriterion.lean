/- GID: D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseCriterion
   generality: G
   mirror-B: D5/B/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseCriterion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: First-order purity loss determines first-order modular energy exactly when at most two nonzero populations occur. -/

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section
namespace D5.S3.Quantum.Divergence.TraceEntropy.PurityModularResponseCriterion

variable {ι : Type*} [Fintype ι]

/-- The diagonal density of a fully pinched normalized amplitude vector. -/
def population (a : ι → ℝ) (i : ι) : ℝ := a i ^ 2 / ∑ j, a j ^ 2

/-- One minus the trace of the squared diagonal density. -/
def deficit (a : ι → ℝ) : ℝ := 1 - ∑ i, population a i ^ 2

/-- The expectation of fixed level energies `K` in the pinched density of `a`. -/
def modularMean (K a : ι → ℝ) : ℝ := ∑ i, population a i * K i

/-- The first variation of the purity deficit at `m` along the amplitude velocity `v`. -/
def purityResponse (m v : ι → ℝ) : ℝ :=
  deriv (fun t : ℝ => deficit (fun i => m i + t * v i)) 0

/-- The first variation at `m`, along the amplitude velocity `v`, of the expectation of the
fixed level energies `K`. -/
def modularResponse (m K v : ι → ℝ) : ℝ :=
  deriv (fun t : ℝ => modularMean K (fun i => m i + t * v i)) 0

/-- The set of values taken by the populations of the occupied levels. -/
def occupiedValues (m : ι → ℝ) : Set ℝ := population m '' {i | m i ≠ 0}

private def rate (m v : ι → ℝ) (i : ι) : ℝ :=
  (2 * m i * v i * (∑ j, m j ^ 2) - m i ^ 2 * ∑ j, 2 * m j * v j) / (∑ j, m j ^ 2) ^ 2

private theorem population_deriv (m v : ι → ℝ) (hm : ∑ j, m j ^ 2 ≠ 0) (i : ι) :
    HasDerivAt (fun t : ℝ => population (fun j => m j + t * v j) i) (rate m v i) 0 := by
  have hs (j : ι) : HasDerivAt (fun t : ℝ => (m j + t * v j) ^ 2) (2 * m j * v j) 0 := by
    have h := (((hasDerivAt_const (0 : ℝ) (m j)).fun_add
      ((hasDerivAt_id (0 : ℝ)).mul_const (v j))).fun_pow 2)
    simpa [mul_assoc] using! h
  have h := (hs i).div (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hs j))
    (by simpa using hm)
  simpa [rate] using! h

private theorem purityResponse_eq (m v : ι → ℝ) (hm : ∑ j, m j ^ 2 ≠ 0) :
    purityResponse m v = -2 * ∑ i, rate m v i * population m i := by
  have h := (HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (population_deriv m v hm i).fun_pow 2)).const_sub 1
  refine (HasDerivAt.deriv (f := fun t : ℝ => deficit (fun j => m j + t * v j)) h).trans ?_
  simp only [zero_mul, add_zero, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by norm_num; ring

private theorem modularResponse_eq (m K v : ι → ℝ) (hm : ∑ j, m j ^ 2 ≠ 0) :
    modularResponse m K v = ∑ i, rate m v i * K i :=
  (HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (population_deriv m v hm i).mul_const (K i))).deriv

private theorem rate_sum (m v : ι → ℝ) : ∑ i, rate m v i = 0 := by
  unfold rate
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  ring_nf

private theorem rate_zero (m v : ι → ℝ) (i : ι) (h : m i = 0) : rate m v i = 0 := by
  simp [rate, h]

/-- Every zero-sum population rate supported on the occupied levels is realised. -/
private theorem exists_rate_eq (m q : ι → ℝ) (hm : ∑ j, m j ^ 2 ≠ 0)
    (h0 : ∀ i, m i = 0 → q i = 0) (hq : ∑ i, q i = 0) : ∃ v, rate m v = q := by
  refine ⟨fun i => (∑ j, m j ^ 2) * q i / (2 * m i), ?_⟩
  have h1 (i : ι) : 2 * m i * ((∑ j, m j ^ 2) * q i / (2 * m i)) = (∑ j, m j ^ 2) * q i := by
    by_cases hi : m i = 0
    · simp [hi, h0 i hi]
    · field_simp
  funext i
  simp only [rate, h1, ← Finset.mul_sum, hq]
  field_simp
  ring

/-- Three points of the graph of the logarithm are never collinear. -/
private theorem log_not_collinear {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (z - y) * Real.log x + (x - z) * Real.log y + (y - x) * Real.log z ≠ 0 := by
  have key {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (hab : a < b) (hbc : b < c) :
      (c - b) * Real.log a + (a - c) * Real.log b + (b - a) * Real.log c < 0 := by
    have h := strictConcaveOn_log_Ioi.slope_anti_adjacent
      (Set.mem_Ioi.2 ha) (Set.mem_Ioi.2 hc) hab hbc
    rw [div_lt_div_iff₀ (sub_pos.2 hbc) (sub_pos.2 hab)] at h
    linarith
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3
  · exact (key hx hz h1 h3).ne
  · have := key hx hy h2 h3; intro h; linarith
  · linarith
  · have := key hz hy h2 h1; intro h; linarith
  · have := key hy hz h1 h2; intro h; linarith
  · linarith
  · have := key hy hx h3 h2; intro h; linarith
  · have := key hz hx h3 h1; intro h; linarith

private theorem response_of_affine (m K : ι → ℝ) (hN : ∑ j, m j ^ 2 ≠ 0) (c d : ℝ)
    (h : ∀ i, m i ≠ 0 → K i = -(2 * c * population m i) + d) (v : ι → ℝ) :
    modularResponse m K v = c * purityResponse m v := by
  rw [modularResponse_eq m K v hN, purityResponse_eq m v hN]
  have hi (i : ι) : rate m v i * K i =
      -(2 * c) * (rate m v i * population m i) + rate m v i * d := by
    by_cases h0 : m i = 0
    · simp [rate_zero m v i h0]
    · rw [h i h0]; ring
  simp_rw [hi, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, rate_sum]
  ring

/-- Let `m` be a nonzero real amplitude vector on a finite index set and let `K` be its modular
energies: `K i = -log (population m i)` at occupied levels, arbitrary at empty levels. The first
variation of the expectation of `K` is a fixed multiple of the first variation of the purity
deficit in every direction, equivalently vanishes whenever the latter does, if and only if the
occupied populations take at most two values. For exactly two values the multiple is unique,
positive and explicit. Either variation vanishes identically exactly when one value occurs. -/
theorem purity_modular_response_criterion (m K : ι → ℝ) (hm : m ≠ 0)
    (hK : ∀ i, m i ≠ 0 → K i = -Real.log (population m i)) :
    ((∃ c : ℝ, ∀ v : ι → ℝ, modularResponse m K v = c * purityResponse m v) ↔
        (occupiedValues m).encard ≤ 2) ∧
      ((∀ v : ι → ℝ, purityResponse m v = 0 → modularResponse m K v = 0) ↔
        (occupiedValues m).encard ≤ 2) ∧
      (∀ x y : ℝ, x ≠ y → occupiedValues m = {x, y} →
        0 < (Real.log x - Real.log y) / (2 * (x - y)) ∧
        ∀ c : ℝ, (∀ v : ι → ℝ, modularResponse m K v = c * purityResponse m v) ↔
          c = (Real.log x - Real.log y) / (2 * (x - y))) ∧
      ((∀ v : ι → ℝ, purityResponse m v = 0) ↔ (occupiedValues m).Subsingleton) ∧
      ((∀ v : ι → ℝ, modularResponse m K v = 0) ↔ (occupiedValues m).Subsingleton) := by
  classical
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hm
  have hk : m k ≠ 0 := hk
  have hN0 : 0 < ∑ j, m j ^ 2 := lt_of_lt_of_le (by positivity)
    (Finset.single_le_sum (f := fun j => m j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k))
  have hN := hN0.ne'
  have hpos (i : ι) (hi : m i ≠ 0) : 0 < population m i := div_pos (by positivity) hN0
  have hmem (i : ι) (hi : m i ≠ 0) : population m i ∈ occupiedValues m := ⟨i, hi, rfl⟩
  -- purity-stationary directions detect a third value
  have hnec (h : ∀ v : ι → ℝ, purityResponse m v = 0 → modularResponse m K v = 0) :
      (occupiedValues m).encard ≤ 2 := by
    by_contra hcon
    have hfin : (occupiedValues m).Finite := (Set.toFinite _).image _
    rw [not_le, ← hfin.cast_ncard_eq] at hcon
    obtain ⟨_, _, _, ⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩, ⟨l, hl, rfl⟩, hij, hil, hjl⟩ :=
      (Set.two_lt_ncard_iff hfin).1 (by exact_mod_cast hcon)
    set x := population m i with hx
    set y := population m j with hy
    set z := population m l with hz
    let q : ι → ℝ := fun n => (z - y) * (if n = i then 1 else 0) +
      (x - z) * (if n = j then 1 else 0) + (y - x) * (if n = l then 1 else 0)
    have hsum (f : ι → ℝ) :
        ∑ n, q n * f n = (z - y) * f i + (x - z) * f j + (y - x) * f l := by
      simp [q, add_mul, Finset.sum_add_distrib]
    obtain ⟨v, hv⟩ := exists_rate_eq m q hN
      (fun n hn => by
        have h1 : n ≠ i := fun e => hi (e ▸ hn)
        have h2 : n ≠ j := fun e => hj (e ▸ hn)
        have h3 : n ≠ l := fun e => hl (e ▸ hn)
        simp [q, h1, h2, h3])
      (by have := hsum fun _ => 1; simp only [mul_one] at this; rw [this]; ring)
    have hM := h v (by
      rw [purityResponse_eq m v hN, hv, hsum, ← hx, ← hy, ← hz]; ring)
    rw [modularResponse_eq m K v hN, hv, hsum, hK i hi, hK j hj, hK l hl] at hM
    exact log_not_collinear (hpos i hi) (hpos j hj) (hpos l hl) hij hil hjl (by linarith)
  have htwo (x y : ℝ) (hxy : x ≠ y) (hset : occupiedValues m = {x, y}) (v : ι → ℝ) :
      modularResponse m K v =
        (Real.log x - Real.log y) / (2 * (x - y)) * purityResponse m v := by
    have hs : x - y ≠ 0 := sub_ne_zero.2 hxy
    refine response_of_affine m K hN _
      (2 * ((Real.log x - Real.log y) / (2 * (x - y))) * y - Real.log y) (fun i hi => ?_) v
    have h := hmem i hi
    rw [hK i hi]
    rw [hset] at h
    rcases h with h | h
    · rw [h]; field_simp; ring
    · rw [Set.mem_singleton_iff.1 h]; ring
  have hone (hs : (occupiedValues m).Subsingleton) (v : ι → ℝ) :
      purityResponse m v = 0 ∧ modularResponse m K v = 0 := by
    have hc (c : ℝ) : modularResponse m K v = c * purityResponse m v :=
      response_of_affine m K hN c
        (2 * c * population m k - Real.log (population m k)) (fun i hi => by
          rw [hK i hi, hs (hmem i hi) (hmem k hk)]; ring) v
    have h0 := hc 0
    have h1 := hc 1
    constructor <;> linarith
  have hsuf (h : (occupiedValues m).encard ≤ 2) :
      ∃ c : ℝ, ∀ v : ι → ℝ, modularResponse m K v = c * purityResponse m v := by
    by_cases hs : (occupiedValues m).Subsingleton
    · exact ⟨0, fun v => by rw [(hone hs v).2, zero_mul]⟩
    · have hlt : 1 < (occupiedValues m).encard :=
        Set.one_lt_encard_iff_nontrivial.2 (Set.not_subsingleton_iff.1 hs)
      have h2 : (2 : ℕ∞) ≤ (occupiedValues m).encard := by
        simpa [one_add_one_eq_two] using Order.add_one_le_of_lt hlt
      obtain ⟨x, y, hxy, hset⟩ := Set.encard_eq_two.1 (le_antisymm h h2)
      exact ⟨_, htwo x y hxy hset⟩
  have hker : (∃ c : ℝ, ∀ v : ι → ℝ, modularResponse m K v = c * purityResponse m v) →
      ∀ v : ι → ℝ, purityResponse m v = 0 → modularResponse m K v = 0 := by
    rintro ⟨c, hc⟩ v hv
    rw [hc v, hv, mul_zero]
  -- transferring weight between two occupied levels
  have hpair (i j : ι) (hi : m i ≠ 0) (hj : m j ≠ 0) :
      ∃ v, purityResponse m v = -2 * (population m i - population m j) ∧
        modularResponse m K v = K i - K j := by
    let q : ι → ℝ := fun n => (if n = i then 1 else 0) - (if n = j then 1 else 0)
    have hsum (f : ι → ℝ) : ∑ n, q n * f n = f i - f j := by
      simp [q, sub_mul, Finset.sum_sub_distrib]
    obtain ⟨v, hv⟩ := exists_rate_eq m q hN
      (fun n hn => by
        have h1 : n ≠ i := fun e => hi (e ▸ hn)
        have h2 : n ≠ j := fun e => hj (e ▸ hn)
        simp [q, h1, h2])
      (by simpa using hsum fun _ => 1)
    exact ⟨v, by rw [purityResponse_eq m v hN, hv, hsum],
      by rw [modularResponse_eq m K v hN, hv, hsum]⟩
  refine ⟨⟨fun h => hnec (hker h), hsuf⟩, ⟨hnec, fun h => hker (hsuf h)⟩, ?_,
    ⟨fun h => ?_, fun h v => (hone h v).1⟩, ⟨fun h => ?_, fun h v => (hone h v).2⟩⟩
  rotate_left
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    obtain ⟨v, hv, -⟩ := hpair i j hi hj
    linarith [h v]
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    obtain ⟨v, -, hv⟩ := hpair i j hi hj
    rw [h v, hK i hi, hK j hj] at hv
    exact Real.log_injOn_pos (Set.mem_Ioi.2 (hpos i hi)) (Set.mem_Ioi.2 (hpos j hj))
      (by linarith)
  intro x y hxy hset
  obtain ⟨i, hi, hix⟩ : x ∈ occupiedValues m := by rw [hset]; simp
  obtain ⟨j, hj, hjy⟩ : y ∈ occupiedValues m := by rw [hset]; simp
  have hx : 0 < x := hix ▸ hpos i hi
  have hy : 0 < y := hjy ▸ hpos j hj
  refine ⟨?_, fun c => ⟨fun hc => ?_, fun h => h ▸ htwo x y hxy hset⟩⟩
  · rcases lt_or_gt_of_ne hxy with h | h
    · exact div_pos_of_neg_of_neg (sub_neg.2 (Real.log_lt_log hx h)) (by linarith)
    · exact div_pos (sub_pos.2 (Real.log_lt_log hy h)) (by linarith)
  · obtain ⟨v, hv, -⟩ := hpair i j hi hj
    have h := hc v
    rw [htwo x y hxy hset v] at h
    refine (mul_right_cancel₀ ?_ h).symm
    rw [hv, hix, hjy]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.2 hxy)

end D5.S3.Quantum.Divergence.TraceEntropy.PurityModularResponseCriterion
