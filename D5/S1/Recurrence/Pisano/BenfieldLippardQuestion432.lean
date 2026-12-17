/- GID: D5/S1/Recurrence/Pisano/BenfieldLippardQuestion432
   generality: G
   mirror-B: D5/B/S1/Recurrence/Pisano/BenfieldLippardQuestion432
   mirror-E: none(waiver:formal-unit-only)
   anchors: []
   utility: none
   digest: A two-adic rank criterion gives the order-one case of Question 4.32. -/

import D5.S1.Recurrence.LucasCompanion
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

set_option autoImplicit false

namespace D5.S1.Recurrence.Pisano.BenfieldLippardQuestion432

open LucasEvenDescent

/-- The K-Fibonacci recurrence over the integers. -/
def kFib (K : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | i + 2 => K * kFib K (i + 1) + kFib K i

/-- Reducing the integer recurrence gives the Lucas sequence with coefficients (K, -1). -/
private theorem intCast_kFib_eq_lucasU {R : Type*} [CommRing R] (K : ℤ) :
    ∀ i : ℕ, (kFib K i : R) = lucasU (K : R) (-1 : Rˣ) (i : ℤ) := by
  obtain ⟨hzero, hone, hstep⟩ := lucas_recurrence (K : R) (-1 : Rˣ)
  refine Nat.twoStepInduction ?_ ?_ ?_
  · simpa [kFib] using hzero.symm
  · simpa [kFib] using hone.symm
  · intro i hi hi₁
    rw [kFib, Int.cast_add, Int.cast_mul, hi, hi₁]
    simpa [Int.natCast_add] using (hstep (i : ℤ)).symm

/-- The rank of apparition of the K-Fibonacci sequence, for positive moduli. -/
noncomputable def rank (K : ℤ) (d : ℕ) : ℕ :=
  entryPoint (K : ZMod d) (-1 : (ZMod d)ˣ)

/-- A natural index is a modular zero exactly when the rank divides it. -/
private theorem kFib_mod_eq_zero_iff_rank_dvd (K : ℤ) (d i : ℕ) :
    (kFib K i : ZMod d) = 0 ↔ rank K d ∣ i := by
  unfold rank
  rw [intCast_kFib_eq_lucasU, lucas_eq_zero_iff_entry_dvd, Int.natCast_dvd_natCast]

/-- Equivalently, the modulus divides the integer term exactly at multiples of the rank. -/
private theorem dvd_kFib_iff_rank_dvd (K : ℤ) (d i : ℕ) :
    (d : ℤ) ∣ kFib K i ↔ rank K d ∣ i :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd (kFib K i) d).symm.trans
    (kFib_mod_eq_zero_iff_rank_dvd K d i)

/-- At positive modulus the rank is the least positive index with a divisible term. -/
private theorem rank_spec (K : ℤ) (d : ℕ) (hd : 0 < d) :
    0 < rank K d ∧ (d : ℤ) ∣ kFib K (rank K d) ∧
      ∀ i : ℕ, 0 < i → (d : ℤ) ∣ kFib K i → rank K d ≤ i := by
  have : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have hpos : 0 < rank K d := (entry_point_spec (K : ZMod d) (-1 : (ZMod d)ˣ)).1
  refine ⟨hpos, (dvd_kFib_iff_rank_dvd K d _).2 (dvd_refl _), ?_⟩
  intro i hi hdiv
  exact Nat.le_of_dvd hi ((dvd_kFib_iff_rank_dvd K d i).1 hdiv)

/-- The entry points satisfy the rank lcm law for all natural moduli.
For positive moduli, `rank_spec` identifies them with the first positive zero indices. -/
private theorem rank_lcm (K : ℤ) (m n : ℕ) :
    rank K (Nat.lcm m n) = Nat.lcm (rank K m) (rank K n) := by
  have hdvd (i : ℕ) : rank K (Nat.lcm m n) ∣ i ↔ Nat.lcm (rank K m) (rank K n) ∣ i := by
    calc
      rank K (Nat.lcm m n) ∣ i ↔ (Nat.lcm m n : ℤ) ∣ kFib K i :=
        (dvd_kFib_iff_rank_dvd K (Nat.lcm m n) i).symm
      _ ↔ (m : ℤ) ∣ kFib K i ∧ (n : ℤ) ∣ kFib K i := by
        rw [← Int.lcm_natCast_natCast, Int.coe_lcm_dvd_iff]
      _ ↔ Nat.lcm (rank K m) (rank K n) ∣ i := by
        rw [dvd_kFib_iff_rank_dvd, dvd_kFib_iff_rank_dvd, Nat.lcm_dvd_iff]
  exact Nat.dvd_antisymm ((hdvd _).2 (dvd_refl _)) ((hdvd _).1 (dvd_refl _))

section

open Matrix LucasCompanion

/-- The paper's companion unit for the recurrence with coefficients `K, 1`. -/
private def kCompanion (K : ℤ) (m : ℕ) : (Matrix (Fin 2) (Fin 2) (ZMod m))ˣ :=
  companion (K : ZMod m) (-1)

/-- Reduction sends the actual companion unit at the larger modulus to the smaller one. -/
private theorem kCompanion_reduce (K : ℤ) {d m : ℕ} (h : d ∣ m) :
    Units.map ((ZMod.castHom h (ZMod d)).mapMatrix (m := Fin 2)).toMonoidHom
      (kCompanion K m) = kCompanion K d := by
  apply Units.ext
  ext i j
  change ZMod.castHom h (ZMod d) ((kCompanion K m).val i j) = (kCompanion K d).val i j
  fin_cases i <;> fin_cases j <;> simp [kCompanion, companion, map_intCast, ZMod.cast_one h]

private theorem reduce_eq_iff {m n : ℕ} (x y : ZMod (m.lcm n)) :
    x = y ↔
      ZMod.castHom (Nat.dvd_lcm_left m n) (ZMod m) x =
        ZMod.castHom (Nat.dvd_lcm_left m n) (ZMod m) y ∧
      ZMod.castHom (Nat.dvd_lcm_right m n) (ZMod n) x =
        ZMod.castHom (Nat.dvd_lcm_right m n) (ZMod n) y := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
  simp only [map_intCast, ZMod.intCast_eq_intCast_iff_dvd_sub]
  simpa only [Int.lcm_natCast_natCast] using
    (Int.coe_lcm_dvd_iff (a := (m : ℤ)) (b := (n : ℤ)) (c := b - a))

/-- Identity of a companion power at the lcm is detected by its two reductions. -/
private theorem kCompanion_pow_lcm_eq_one_iff (K : ℤ) (m n k : ℕ) :
    kCompanion K (m.lcm n) ^ k = 1 ↔
      kCompanion K m ^ k = 1 ∧ kCompanion K n ^ k = 1 := by
  let left := Units.map ((ZMod.castHom (Nat.dvd_lcm_left m n)
    (ZMod m)).mapMatrix (m := Fin 2)).toMonoidHom
  let right := Units.map ((ZMod.castHom (Nat.dvd_lcm_right m n)
    (ZMod n)).mapMatrix (m := Fin 2)).toMonoidHom
  have hl : left (kCompanion K (m.lcm n) ^ k) = kCompanion K m ^ k := by
    rw [map_pow]
    exact congrArg (fun u => u ^ k) (kCompanion_reduce K _)
  have hr : right (kCompanion K (m.lcm n) ^ k) = kCompanion K n ^ k := by
    rw [map_pow]
    exact congrArg (fun u => u ^ k) (kCompanion_reduce K _)
  rw [← hl, ← hr, ← map_one left, ← map_one right]
  constructor
  · rintro h
    exact ⟨congrArg left h, congrArg right h⟩
  · rintro ⟨hleft, hright⟩
    apply Units.ext
    ext i j
    exact (reduce_eq_iff _ _).mpr
      ⟨congrArg (fun u => u.val i j) hleft, congrArg (fun u => u.val i j) hright⟩

/-- The matrix period at the lcm is the lcm of the local matrix periods. -/
private theorem kMatrixPeriod_lcm (K : ℤ) (m n : ℕ) :
    matrixPeriod (K : ZMod (m.lcm n)) (-1) =
      Nat.lcm (matrixPeriod (K : ZMod m) (-1)) (matrixPeriod (K : ZMod n) (-1)) := by
  have hd (k : ℕ) :
      matrixPeriod (K : ZMod (m.lcm n)) (-1) ∣ k ↔
        Nat.lcm (matrixPeriod (K : ZMod m) (-1)) (matrixPeriod (K : ZMod n) (-1)) ∣ k := by
    simp only [matrixPeriod, Nat.lcm_dvd_iff, orderOf_dvd_iff_pow_eq_one]
    exact kCompanion_pow_lcm_eq_one_iff K m n k
  exact Nat.dvd_antisymm ((hd _).mpr (dvd_refl _)) ((hd _).mp (dvd_refl _))

/-- One step of the paper's recurrence on the ordered state `(Fₖ, Fₖ₊₁)`. -/
def kStep (K : ℤ) (m : ℕ) (state : ZMod m × ZMod m) : ZMod m × ZMod m :=
  (state.2, (K : ZMod m) * state.2 + state.1)

private theorem kStep_iterate (K : ℤ) (m k : ℕ) :
    (kStep K m)^[k] (0, 1) =
      (lucasU (K : ZMod m) (-1) (k : ℤ), lucasU (K : ZMod m) (-1) ((k : ℤ) + 1)) := by
  have h := lucas_recurrence (K : ZMod m) (-1)
  induction k with
  | zero => simp [h.1, h.2.1]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ]
    simp [kStep, show (k : ℤ) + 1 + 1 = (k : ℤ) + 2 by omega, h.2.2]

/-- Returning to the initial state is equivalent to identity of the companion power. -/
private theorem kStep_return_iff (K : ℤ) (m k : ℕ) :
    (kStep K m)^[k] (0, 1) = (0, 1) ↔ kCompanion K m ^ k = 1 := by
  rw [kStep_iterate, Prod.mk.injEq]
  have h := companion_power_shape (K : ZMod m) (-1) (k : ℤ)
  change (↑(kCompanion K m ^ (k : ℤ)) : Matrix (Fin 2) (Fin 2) (ZMod m)) = _ at h
  rw [zpow_natCast] at h
  constructor
  · rintro ⟨hzero, hone⟩
    apply Units.ext
    rw [h, hzero, hone]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro hpow
    rw [hpow] at h
    exact ⟨by simpa [Matrix.one_apply] using
      (congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod m) => A 1 0) h).symm,
      by simpa [Matrix.one_apply] using
      (congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod m) => A 0 0) h).symm⟩

/-- The least return time of the initial recurrence state. -/
noncomputable def kPeriod (K : ℤ) (m : ℕ) : ℕ :=
  Function.minimalPeriod (kStep K m) (0, 1)

private theorem kPeriod_eq_matrixPeriod (K : ℤ) (m : ℕ) :
    kPeriod K m = matrixPeriod (K : ZMod m) (-1) := by
  apply Nat.dvd_antisymm
  · apply Function.IsPeriodicPt.minimalPeriod_dvd
    exact (kStep_return_iff K m _).mpr (pow_orderOf_eq_one (kCompanion K m))
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    exact (kStep_return_iff K m _).mp (Function.isPeriodicPt_minimalPeriod (kStep K m) (0, 1))

/-- At a positive modulus the period is the first positive return of `(0, 1)`. -/
private theorem kPeriod_first_return (K : ℤ) (m : ℕ) (hm : 0 < m) :
    IsLeast {k : ℕ | 0 < k ∧ (kStep K m)^[k] (0, 1) = (0, 1)} (kPeriod K m) := by
  have hpos : 0 < kPeriod K m := by
    rw [kPeriod_eq_matrixPeriod]
    exact matrixPeriod_zmod_pos m hm (K : ZMod m) (-1)
  refine ⟨⟨hpos, Function.isPeriodicPt_minimalPeriod (kStep K m) (0, 1)⟩, ?_⟩
  intro k hk
  exact Nat.le_of_dvd hk.1 (Function.IsPeriodicPt.minimalPeriod_dvd hk.2)

/-- Benfield–Lippard's state period over an lcm, including overlapping positive moduli. -/
private theorem kPeriod_lcm (K : ℤ) (m n : ℕ) :
    kPeriod K (m.lcm n) = (kPeriod K m).lcm (kPeriod K n) := by
  simp only [kPeriod_eq_matrixPeriod, kMatrixPeriod_lcm]

end

private theorem lcm_dvd_lcm_mul (a b w : ℕ) : a.lcm b ∣ a.lcm (w * b) :=
  Nat.lcm_dvd (Nat.dvd_lcm_left _ _)
    ((dvd_mul_left b w).trans (Nat.dvd_lcm_right _ _))

private theorem lcm_mul_div_eq_one_iff_dvd {a b w : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a.lcm (w * b) / a.lcm b = 1 ↔ w * b ∣ a.lcm b := by
  constructor
  · intro h
    have heq := Nat.div_mul_cancel (lcm_dvd_lcm_mul a b w)
    rw [h, one_mul] at heq
    rw [heq]
    exact Nat.dvd_lcm_right _ _
  · intro h
    have heq := Nat.dvd_antisymm (lcm_dvd_lcm_mul a b w)
      (Nat.lcm_dvd (Nat.dvd_lcm_left _ _) h)
    rw [← heq, Nat.div_self (Nat.lcm_pos ha hb)]

private theorem lcm_pow_two_mul_div_eq_one_iff {a b k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    a.lcm (2 ^ k * b) / a.lcm b = 1 ↔ padicValNat 2 b + k ≤ padicValNat 2 a := by
  rw [lcm_mul_div_eq_one_iff_dvd ha hb,
    ← Nat.factorization_le_iff_dvd (mul_ne_zero (pow_ne_zero _ (by decide)) hb.ne')
      (Nat.lcm_ne_zero ha.ne' hb.ne'),
    Nat.factorization_mul (pow_ne_zero _ (by decide)) hb.ne',
    Nat.prime_two.factorization_pow, Nat.factorization_lcm ha.ne' hb.ne']
  rw [← Nat.factorization_def b Nat.prime_two, ← Nat.factorization_def a Nat.prime_two]
  constructor
  · intro h
    have htwo := h 2
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.sup_apply] at htwo
    change k + b.factorization 2 ≤ max (a.factorization 2) (b.factorization 2) at htwo
    omega
  · intro h p
    by_cases hp : p = 2
    · subst p
      simpa only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.sup_apply,
        add_comm k] using h.trans (le_max_left (a.factorization 2) (b.factorization 2))
    · simpa only [Finsupp.add_apply, Finsupp.single_eq_of_ne hp, zero_add,
        Finsupp.sup_apply] using le_max_right (a.factorization p) (b.factorization p)

private theorem lcm_mul_div_eq_one_iff {a b w : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hw : w = 2 ∨ w = 4) :
    a.lcm (w * b) / a.lcm b = 1 ↔ padicValNat 2 b + padicValNat 2 w ≤ padicValNat 2 a := by
  rcases hw with rfl | rfl
  · have hv : padicValNat 2 2 = 1 := padicValNat.self (by decide)
    simpa only [hv, pow_one] using lcm_pow_two_mul_div_eq_one_iff ha hb (k := 1) (by decide)
  · have hv : padicValNat 2 4 = 2 := by
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact padicValNat.prime_pow (p := 2) 2
    simpa only [hv, show (2 : ℕ) ^ 2 = 4 by decide] using lcm_pow_two_mul_div_eq_one_iff ha hb (k := 2) (by decide)

/-- The recurrence state is the reduction of two consecutive integer K-Fibonacci terms. -/
private theorem kStep_iterate_eq_kFib (K : ℤ) (d j : ℕ) :
    Nat.iterate (kStep K d) j (0, 1) = ((kFib K j : ZMod d), (kFib K (j + 1) : ZMod d)) := by
  simp [kStep_iterate, intCast_kFib_eq_lucasU]

private theorem rank_dvd_period (K : ℤ) {d : ℕ} (hd : 0 < d) : rank K d ∣ kPeriod K d := by
  have hreturn := (kPeriod_first_return K d hd).1.2
  rw [kStep_iterate_eq_kFib, Prod.mk.injEq] at hreturn
  exact (kFib_mod_eq_zero_iff_rank_dvd K d _).mp hreturn.1

/-- The order counts all zeros with indices in the half-open interval `[0, period)`. -/
noncomputable def order (K : ℤ) (d : ℕ) : ℕ :=
  ((Finset.range (kPeriod K d)).filter (fun j => (kFib K j : ZMod d) = 0)).card

private theorem order_eq_period_div_rank (K : ℤ) {d : ℕ} (hd : 0 < d) :
    order K d = kPeriod K d / rank K d := by
  have hr := (rank_spec K d hd).1
  have hmul := Nat.mul_div_cancel' (rank_dvd_period K hd)
  unfold order
  rw [← Finset.card_range (kPeriod K d / rank K d)]
  symm
  refine Finset.card_bij (fun j _ => rank K d * j) ?_ ?_ ?_
  · intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · calc
        rank K d * j < rank K d * (kPeriod K d / rank K d) :=
          Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) hr
        _ = kPeriod K d := hmul
    · exact (kFib_mod_eq_zero_iff_rank_dvd K d _).mpr ⟨j, rfl⟩
  · intro i _ j _ heq
    exact Nat.eq_of_mul_eq_mul_left hr heq
  · intro j hj
    obtain ⟨hjlt, hjzero⟩ := Finset.mem_filter.mp hj
    obtain ⟨i, hi⟩ := (kFib_mod_eq_zero_iff_rank_dvd K d j).mp hjzero
    refine ⟨i, Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_left (a := rank K d) ?_), hi.symm⟩
    rw [hmul, ← hi]
    exact Finset.mem_range.mp hjlt

private theorem rank_mul_order_eq_period (K : ℤ) {d : ℕ} (hd : 0 < d) :
    rank K d * order K d = kPeriod K d := by
  rw [order_eq_period_div_rank K hd]
  exact Nat.mul_div_cancel' (rank_dvd_period K hd)

private theorem order_lcm_eq_quotient (K : ℤ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hₘ : order K m = 1) :
    order K (m.lcm n) =
      (rank K m).lcm (order K n * rank K n) / (rank K m).lcm (rank K n) := by
  have hpm := (rank_mul_order_eq_period K hm).symm
  have hpn := (rank_mul_order_eq_period K hn).symm
  rw [hₘ, mul_one] at hpm
  rw [order_eq_period_div_rank K (Nat.lcm_pos hm hn), rank_lcm K m n, kPeriod_lcm K m n,
    hpm, hpn,
    mul_comm (rank K n) (order K n)]

/-- The criterion in Benfield and Lippard's Question 4.32. -/
theorem question432_exact (K : ℤ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (_hK : Even K) (_hmn : Even m ∨ Even n)
    (hmOrder : order K m = 1) (hnOrder : order K n = 2 ∨ order K n = 4) :
    order K (Nat.lcm m n) = 1 ↔
      padicValNat 2 (rank K n) + padicValNat 2 (order K n) ≤ padicValNat 2 (rank K m) := by
  rw [order_lcm_eq_quotient K hm hn hmOrder]
  exact lcm_mul_div_eq_one_iff (rank_spec K m hm).1 (rank_spec K n hn).1 hnOrder

end D5.S1.Recurrence.Pisano.BenfieldLippardQuestion432
