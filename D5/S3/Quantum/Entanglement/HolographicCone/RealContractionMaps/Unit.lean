/- GID: D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.BooleanContractionCompleteBalancedDistinctUnit; result=D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.balanced_distinct_unit_refutation; claim=D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Unit.BooleanContractionCompleteBalancedDistinctUnit
   digest: Unit-weight Boolean separation with distinct subsystem columns. -/
module
public import D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps.Coarea
public import D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps.Finite
/-! Unit-weight Boolean separation with distinct subsystem columns. -/
set_option autoImplicit false
open Finset
attribute [local instance 10] Classical.propDecidable
noncomputable section
namespace D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
@[expose] public def dx : Fin 12 → Cube 12 :=
  ![![false, false, false, false, false, false, false, false, false, false, false, false],
    ![false, true, true, true, true, false, false, false, false, false, false, false],
    ![false, true, true, true, true, true, false, false, false, false, false, true],
    ![true, false, true, true, true, true, false, false, false, false, true, false],
    ![true, true, false, true, true, true, false, false, false, true, false, false],
    ![true, true, true, false, true, true, false, false, true, false, false, false],
    ![true, true, true, true, false, true, false, true, false, false, false, false],
    ![true, true, true, true, true, false, true, false, false, false, false, false],
    ![true, true, true, true, true, true, true, false, false, false, false, true],
    ![true, false, false, false, false, false, false, false, false, false, false, false],
    ![true, true, false, false, false, false, false, false, false, false, false, false],
    ![true, true, false, true, false, false, false, false, false, false, false, false]]
@[expose] public def dy : Fin 12 → Cube 8 :=
  ![![false, false, false, false, false, false, false, false],
    ![false, false, false, false, true, true, true, true],
    ![false, false, true, true, true, true, true, true],
    ![false, true, false, true, true, true, true, true],
    ![false, true, true, false, true, true, true, true],
    ![true, false, false, true, true, true, true, true],
    ![true, false, true, false, true, true, true, true],
    ![true, true, false, false, true, true, true, true],
    ![true, true, true, true, true, true, true, true],
    ![false, false, false, false, true, false, false, false],
    ![false, false, false, false, true, true, false, false],
    ![false, false, false, false, true, true, true, false]]
@[expose] public def core (u : Cube 6) : Cube 4 :=
  ![u 0 && u 1 && u 2, u 0 && u 3 && u 4, u 1 && u 3 && u 5, u 2 && u 4 && u 5]
@[expose] public def lowerBlock (u : Cube 6) : Fin 8 → ℕ :=
  let a := core u
  let t := 2 * countD u (fun _ => false) - countD a (fun _ => false)
  ![(a 0).toNat, (a 1).toNat, (a 2).toNat, (a 3).toNat,
    min t 2, min (t-2) 2, min (t-4) 2, min (t-6) 2]
@[expose] public def upperBlock (u : Cube 6) : Fin 8 → ℕ :=
  let a := core (fun i => !(u i))
  ![(!(a 0)).toNat, (!(a 1)).toNat, (!(a 2)).toNat, (!(a 3)).toNat, 0, 0, 0, 0]
@[expose] public def firstSix (u : Cube 12) : Cube 6 := fun i => u (Fin.castAdd 6 i)
@[expose] public def lastSix (u : Cube 12) : Cube 6 := fun i => u (Fin.natAdd 6 i)
@[expose] public def twiceMap (u : Cube 12) (j : Fin 8) : ℕ :=
  lowerBlock (firstSix u) j + upperBlock (lastSix u) j
@[expose] public def distinctMap (u : Cube 12) (j : Fin 8) : K := (twiceMap u j : K) / 2
private def gap (a b : ℕ) := (a - b) + (b - a)
private def variation (f g : Fin 8 → ℕ) := ∑ i, gap (f i) (g i)
set_option maxHeartbeats 100000000 in
-- Finite cube enumeration requires the additional reduction budget.
private theorem blocks (u v : Cube 6) :
    variation (lowerBlock u) (lowerBlock v) ≤ 2 * countD u v ∧
    variation (upperBlock u) (upperBlock v) ≤ 2 * countD u v := by
  revert u v
  simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
  decide +kernel
private theorem gap_cast (a b : ℕ) : (gap a b : K) = |(a : K) - (b : K)| := by
  rcases le_total a b with h | h
  · rw [gap, Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [gap, Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
set_option maxHeartbeats 4000000 in
-- Finite cube enumeration requires the additional reduction budget.
public theorem distinct_certificate : IsRealContractionMap (units K dx dy) distinctMap := by
  constructor
  · intro a
    simp only [units, occ_sets]; funext j
    have bd : ∀ b i, twiceMap (dx b) i = 2 * (dy b i).toNat := by decide +kernel
    rw [distinctMap, bd, bits]
    cases dy a j <;> norm_num [bit]
  · intro u v
    have sep : countD u v = countD (firstSix u) (firstSix v) +
        countD (lastSix u) (lastSix v) := by
      unfold countD
      exact Fin.sum_univ_add (a := 6) (b := 6)
        (fun i : Fin 12 => if u i = v i then (0 : ℕ) else 1)
    have h := Nat.add_le_add (blocks (firstSix u) (firstSix v)).1
      (blocks (lastSix u) (lastSix v)).2
    rw [← Nat.mul_add, ← sep] at h
    have q := (Nat.cast_le (α := K)).mpr h
    simp only [variation, Nat.cast_add, Nat.cast_sum, gap_cast, Nat.cast_mul, Nat.cast_ofNat] at q
    rw [← sum_add_distrib] at q
    simp only [units, unit_dist]
    simp only [dist, one_mul, distinctMap, twiceMap, Nat.cast_add,
      ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : K) < 2)]
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, div_le_iff₀' (by norm_num : (0 : K) < 2)]
    apply le_trans _ q
    refine sum_le_sum fun i _ => ?_
    rw [add_sub_add_comm]
    exact abs_add_le _ _
@[expose] public def dcol (i : Fin 20) (a : Fin 12) : Bool := Fin.addCases (dx a) (dy a) i
set_option maxHeartbeats 10000000 in
-- Finite cube enumeration requires the additional reduction budget.
public theorem distinct_columns :
    (∀ a, countD (dx a) (fun _ => false) = countD (dy a) (fun _ => false)) ∧
    (∀ i, dcol i 0 = false ∧ ∃ a, dcol i a = true) ∧
    (∀ i j, i ≠ j → (∃ a, dcol i a ≠ dcol j a) ∧ ∃ a, dcol i a = dcol j a) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
@[expose] public def dcenter : Cube 12 :=
  ![true, true, true, true, true, true, false, false, false, false, false, false]
set_option maxHeartbeats 20000000 in
-- Finite cube enumeration requires the additional reduction budget.
public theorem distinct_obstruction (v : Cube 8) :
    ∃ a, countD dcenter (dx a) < countD v (dy a) := by
  revert v
  simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
  decide +kernel
public theorem balanced_distinct_unit_incomplete :
    (∀ i, (units K dx dy).α i = 1) ∧ (∀ j, (units K dx dy).β j = 1) ∧
    (∀ a, countD (dx a) (fun _ => false) = countD (dy a) (fun _ => false)) ∧
    (∀ i, dcol i 0 = false ∧ ∃ a, dcol i a = true) ∧
    (∀ i j, i ≠ j → (∃ a, dcol i a ≠ dcol j a) ∧ ∃ a, dcol i a = dcol j a) ∧
    (∃ f, IsBoxRealContractionMap (units K dx dy) f) ∧ Valid (units K dx dy) ∧
    ¬ ExistsBooleanContractionMap (units K dx dy) := by
  refine ⟨fun _ => rfl, fun _ => rfl, distinct_columns.1, distinct_columns.2.1,
    distinct_columns.2.2, ⟨_, clamp01_preserves_rcm _ distinct_certificate⟩,
    rcm_valid _ distinct_certificate, ?_⟩
  rintro ⟨f, hb, h⟩
  simp only [units, occ_sets] at hb
  obtain ⟨a, ha⟩ := distinct_obstruction (f dcenter)
  have q := h dcenter (dx a)
  simp only [units, hb, unit_dist] at q
  exact (not_le.mpr ha) (by exact_mod_cast q)
@[expose] public def BooleanContractionCompleteBalancedDistinctUnit : Prop :=
  ∀ (P L R : ℕ) (x : Fin (P + 1) → Cube L) (y : Fin (P + 1) → Cube R),
    (∀ a, countD (x a) (fun _ => false) = countD (y a) (fun _ => false)) →
    (∀ i : Fin (L + R), (Fin.addCases (x 0) (y 0) : Fin (L + R) → Bool) i = false ∧
      ∃ a, (Fin.addCases (x a) (y a) : Fin (L + R) → Bool) i = true) →
    (∀ i j : Fin (L + R), i ≠ j →
      (∃ a, (Fin.addCases (x a) (y a) : Fin (L + R) → Bool) i ≠ Fin.addCases (x a) (y a) j) ∧
      ∃ a, (Fin.addCases (x a) (y a) : Fin (L + R) → Bool) i = Fin.addCases (x a) (y a) j) →
    Valid (units ℚ x y) → ExistsBooleanContractionMap (units ℚ x y)
public theorem balanced_distinct_unit_refutation :
    ¬ BooleanContractionCompleteBalancedDistinctUnit := by
  intro h; have c := balanced_distinct_unit_incomplete (K := ℚ)
  exact c.2.2.2.2.2.2.2 (h 11 12 8 dx dy c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.2.1)
end D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps
set_option linter.style.longLine.maxLineLength 440
