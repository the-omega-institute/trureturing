/- GID: D5/S1/Dynamics/PeriodicOrbits/AsgarliGhiocaCommonTargetRefutation
   generality: I
   mirror-B: D5/B/S1/Dynamics/PeriodicOrbits/AsgarliGhiocaCommonTargetRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S1/Dynamics/PeriodicOrbits/AsgarliGhiocaCommonTargetRefutation.claim; result=D5/S1/Dynamics/PeriodicOrbits/AsgarliGhiocaCommonTargetRefutation.result; claim=D5/S1/Dynamics/PeriodicOrbits/AsgarliGhiocaCommonTargetRefutation.claim
   digest: A degree-12 polynomial in char. 2 refutes Asgarli–Ghioca Question 9.9 (#41668). -/

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Asgarli–Ghioca Question 9.9

The common-target parameter set for `X + (X ^ 4 + X) ^ 3` and the points
`0, 1, ω` is empty over the algebraic closure of `ZMod 2`, where
`ω ^ 2 + ω + 1 = 0`.

See Question 9.9 and §1.1 of the paper. <https://arxiv.org/pdf/2508.06279v2#page=34>
-/

namespace AsgarliGhiocaCommonTargetRefutation

open Function Polynomial

noncomputable section

/-- The universal positive answer to Question 9.9. -/
def claim : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∀ (g : (AlgebraicClosure (ZMod p))[X]),
      2 ≤ g.natDegree →
      (¬ ∀ x y : AlgebraicClosure (ZMod p), g.eval (x + y) = g.eval x + g.eval y) →
      ∀ α₁ α₂ β : AlgebraicClosure (ZMod p),
        Set.Infinite {parameter : AlgebraicClosure (ZMod p) |
          ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
            (fun z => g.eval z + parameter)^[m] α₁ = β ∧
            (fun z => g.eval z + parameter)^[n] α₂ = β}

private abbrev K := AlgebraicClosure (ZMod 2)

private def g : K[X] :=
  X + (X ^ 4 + X) ^ 3

private theorem natDegree_X_pow_add_X {F : Type*} [Field F] (n : ℕ) (hn : 1 < n) :
    ((X : F[X]) ^ n + X).natDegree = n := by
  have hlt : (X : F[X]).natDegree < ((X : F[X]) ^ n).natDegree := by
    simpa only [Polynomial.natDegree_X, Polynomial.natDegree_X_pow] using hn
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

private theorem degree_g : g.natDegree = 12 := by
  have hpow : (((X : K[X]) ^ 4 + X) ^ 3).natDegree = 12 := by
    rw [Polynomial.natDegree_pow, natDegree_X_pow_add_X (F := K) 4 (by decide)]
  have hlt : (X : K[X]).natDegree < (((X : K[X]) ^ 4 + X) ^ 3).natDegree := by
    rw [Polynomial.natDegree_X, hpow]
    decide
  unfold g
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, hpow]

private theorem exists_power_add_eq_one (n : ℕ) (hn : 1 < n) :
    ∃ x : K, x ^ n + x = 1 := by
  let q : K[X] := X ^ n + X + C 1
  have hdegree : q.natDegree = n := by
    change (X ^ n + X + C (1 : K)).natDegree = n
    rw [Polynomial.natDegree_add_C, natDegree_X_pow_add_X (F := K) n hn]
  have hnonconstant : q.natDegree ≠ 0 := by
    rw [hdegree]
    exact (lt_trans Nat.zero_lt_one hn).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root q (Polynomial.degree_ne_of_natDegree_ne hnonconstant)
  have hx' : x ^ n + x + 1 = 0 := by
    simpa only [Polynomial.IsRoot.def, q, Polynomial.eval_add, Polynomial.eval_X_pow,
      Polynomial.eval_X, Polynomial.eval_C] using hx
  exact ⟨x, CharTwo.add_eq_zero.mp hx'⟩

private theorem cube_values {ω : K} (hω : ω ^ 2 + ω = 1) :
    ω ^ 3 = 1 ∧ (ω + 1) ^ 3 = 1 := by
  have hsq : ω ^ 2 = ω + 1 :=
    (CharTwo.add_eq_iff_eq_add.mp hω).trans (add_comm 1 ω)
  have hsq' : (ω + 1) ^ 2 = ω := by
    rw [CharTwo.add_sq, one_pow, hsq, CharTwo.add_cancel_right]
  constructor
  · calc
      ω ^ 3 = ω ^ 2 * ω := pow_succ ω 2
      _ = (ω + 1) * ω := by rw [hsq]
      _ = ω ^ 2 + ω := by rw [add_mul, one_mul, pow_two]
      _ = 1 := hω
  · calc
      (ω + 1) ^ 3 = (ω + 1) ^ 2 * (ω + 1) := pow_succ (ω + 1) 2
      _ = ω * (ω + 1) := by rw [hsq']
      _ = ω ^ 2 + ω := by rw [mul_add, mul_one, pow_two]
      _ = 1 := hω

private theorem fourth_eq_self {c : K} (hc : c ^ 3 = 1) : c ^ 4 = c := by
  calc
    c ^ 4 = c ^ 3 * c := pow_succ c 3
    _ = c := by rw [hc, one_mul]

private theorem ne_zero_of_cube_eq_one {c : K} (hc : c ^ 3 = 1) : c ≠ 0 := by
  intro hz
  rw [hz, zero_pow (by decide : (3 : ℕ) ≠ 0)] at hc
  exact zero_ne_one hc

private def fourthPlus (x : K) : K := x ^ 4 + x

private theorem fourthPlus_add (x y : K) :
    fourthPlus (x + y) = fourthPlus x + fourthPlus y := by
  have hfourth : (x + y) ^ 4 = x ^ 4 + y ^ 4 := add_pow_char_pow x y 2 2
  simp only [fourthPlus, hfourth]
  ac_rfl

private theorem eval_g (x : K) : g.eval x = x + fourthPlus x ^ 3 := by
  simp only [g, fourthPlus, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]

private theorem g_not_additive {ω : K} (hc : ω ^ 3 = 1) (hc' : (ω + 1) ^ 3 = 1) :
    ¬ ∀ x y : K, g.eval (x + y) = g.eval x + g.eval y := by
  obtain ⟨t, htRoot⟩ := exists_power_add_eq_one 4 (by decide)
  have ht : fourthPlus t = 1 := htRoot
  have hmul : fourthPlus (ω * t) = ω := by
    calc
      fourthPlus (ω * t) = ω * fourthPlus t := by
        simp only [fourthPlus, mul_pow, fourth_eq_self hc, mul_add]
      _ = ω := by rw [ht, mul_one]
  have hsum : fourthPlus (t + ω * t) = ω + 1 := by
    rw [fourthPlus_add, ht, hmul, add_comm 1 ω]
  intro hadd
  have h := hadd t (ω * t)
  simp only [eval_g, hsum, ht, hmul, hc, hc', one_pow] at h
  have hone : (1 : K) = 0 := add_left_cancel (calc
    (t + ω * t) + 1 = (t + 1) + (ω * t + 1) := h
    _ = (t + ω * t) + (1 + 1) := by ac_rfl
    _ = (t + ω * t) + 0 := by rw [CharTwo.add_self_eq_zero])
  exact one_ne_zero hone

private def shifted (parameter : K) (x : K) : K := g.eval x + parameter

private theorem iterate_add_shift (parameter c : K) (hc : c ^ 4 = c) (n : ℕ) (x : K) :
    (shifted parameter)^[n] (x + c) = (shifted parameter)^[n] x + c := by
  have hzero : fourthPlus c = 0 := by
    simp only [fourthPlus, hc, CharTwo.add_self_eq_zero]
  have hcommute : Function.Commute (shifted parameter) (fun z => z + c) := by
    intro z
    change g.eval (z + c) + parameter = (g.eval z + parameter) + c
    simp only [eval_g, fourthPlus_add, hzero, add_zero]
    ac_rfl
  exact (hcommute.iterate_left n) x

/-- Translations that commute with every iterate and send zero into its orbit. -/
private def translationHits (f : K → K) : AddSubgroup K where
  carrier := {c | (∀ (n : ℕ) (x : K), f^[n] (x + c) = f^[n] x + c) ∧
    (∃ n : ℕ, f^[n] 0 = c)}
  zero_mem' := by
    refine ⟨?_, 0, Function.iterate_zero_apply f 0⟩
    intro n x
    simp only [add_zero]
  add_mem' := by
    intro a b ha hb
    change (∀ (n : ℕ) (x : K), f^[n] (x + a) = f^[n] x + a) ∧
      (∃ n : ℕ, f^[n] 0 = a) at ha
    change (∀ (n : ℕ) (x : K), f^[n] (x + b) = f^[n] x + b) ∧
      (∃ n : ℕ, f^[n] 0 = b) at hb
    obtain ⟨ha, i, hi⟩ := ha
    obtain ⟨hb, j, hj⟩ := hb
    refine ⟨?_, i + j, ?_⟩
    · intro n x
      rw [← add_assoc x a b, hb n (x + a), ha n x, add_assoc]
    · rw [Function.iterate_add_apply, hj]
      simpa only [zero_add, hi] using hb i (0 : K)
  neg_mem' := by
    intro c hc
    simpa only [CharTwo.neg_eq] using hc

private theorem mem_translationHits (f : K → K) (c : K) :
    c ∈ translationHits f ↔
      (∀ (n : ℕ) (x : K), f^[n] (x + c) = f^[n] x + c) ∧
        (∃ n : ℕ, f^[n] 0 = c) :=
  Iff.rfl

private def firstHitTime (f : K → K) (c : translationHits f) : ℕ := by
  classical
  exact Nat.find ((mem_translationHits f (c : K)).mp c.property).2

private theorem firstHitTime_spec (f : K → K) (c : translationHits f) :
    f^[firstHitTime f c] 0 = (c : K) := by
  classical
  exact Nat.find_spec ((mem_translationHits f (c : K)).mp c.property).2

private theorem natCast_eq_iff_orbit_eq (f : K → K)
    (hperiod : 0 < Function.minimalPeriod f 0) (i j : ℕ) :
    (i : ZMod (Function.minimalPeriod f 0)) = j ↔ f^[i] 0 = f^[j] 0 := by
  rw [ZMod.natCast_eq_natCast_iff' i j (Function.minimalPeriod f 0)]
  rw [← Function.iterate_mod_minimalPeriod_eq (f := f) (x := (0 : K)) (n := i),
    ← Function.iterate_mod_minimalPeriod_eq (f := f) (x := (0 : K)) (n := j)]
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
    (Nat.mod_lt i hperiod) (Nat.mod_lt j hperiod)).symm

/-- The first hit time, taken modulo the least period, respects addition of translations. -/
private def returnIndex (f : K → K) (hperiod : 0 < Function.minimalPeriod f 0) :
    translationHits f →+ ZMod (Function.minimalPeriod f 0) where
  toFun c := firstHitTime f c
  map_zero' := by
    have hzero := (natCast_eq_iff_orbit_eq f hperiod (firstHitTime f 0) 0).2
      ((firstHitTime_spec f 0).trans (Function.iterate_zero_apply f (0 : K)).symm)
    simpa only [Nat.cast_zero] using hzero
  map_add' a b := by
    change (firstHitTime f (a + b) : ZMod (Function.minimalPeriod f 0)) =
      (firstHitTime f a : ZMod (Function.minimalPeriod f 0)) + firstHitTime f b
    rw [← Nat.cast_add]
    apply (natCast_eq_iff_orbit_eq f hperiod _ _).2
    rw [firstHitTime_spec f (a + b), Function.iterate_add_apply, firstHitTime_spec f b]
    change (a : K) + (b : K) = f^[firstHitTime f a] (b : K)
    have hb := ((mem_translationHits f (b : K)).mp b.property).1
    simpa only [zero_add, firstHitTime_spec f a] using (hb (firstHitTime f a) 0).symm

private theorem returnIndex_injective (f : K → K)
    (hperiod : 0 < Function.minimalPeriod f 0) :
    Function.Injective (returnIndex f hperiod) := by
  intro a b h
  change (firstHitTime f a : ZMod (Function.minimalPeriod f 0)) = firstHitTime f b at h
  apply Subtype.ext
  exact (firstHitTime_spec f a).symm.trans
    (((natCast_eq_iff_orbit_eq f hperiod _ _).1 h).trans (firstHitTime_spec f b))

private theorem translationHits_finite (f : K → K)
    (hperiod : 0 < Function.minimalPeriod f 0) : Finite (translationHits f) := by
  let : NeZero (Function.minimalPeriod f (0 : K)) := ⟨hperiod.ne'⟩
  exact Finite.of_injective (returnIndex f hperiod) (returnIndex_injective f hperiod)

private def cyclicTwoTorsion (period : ℕ) : AddSubgroup (ZMod period) :=
  (nsmulAddMonoidHom (α := ZMod period) 2).ker

private theorem cyclicTwoTorsion_card_le (period : ℕ) [NeZero period] :
    Nat.card (cyclicTwoTorsion period) ≤ 2 := by
  classical
  change Nat.card {z : ZMod period // (2 : ℕ) • z = 0} ≤ 2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod period) (by decide : 0 < 2)

private theorem translationHits_card_le_two (f : K → K)
    (hperiod : 0 < Function.minimalPeriod f 0) : Nat.card (translationHits f) ≤ 2 := by
  let period := Function.minimalPeriod f (0 : K)
  let : NeZero period := ⟨hperiod.ne'⟩
  let : Finite (cyclicTwoTorsion period) := by
    change Finite {z : ZMod period // (2 : ℕ) • z = 0}
    infer_instance
  let index := returnIndex f hperiod
  let intoTorsion : translationHits f → cyclicTwoTorsion period := fun c =>
    ⟨index c, by
      change (2 : ℕ) • index c = 0
      have htwo : (2 : ℕ) • c = 0 := by
        rw [two_nsmul]
        apply Subtype.ext
        exact CharTwo.add_self_eq_zero (c : K)
      rw [← map_nsmul, htwo, map_zero]⟩
  have hinjective : Function.Injective intoTorsion := by
    intro a b h
    apply returnIndex_injective f hperiod
    exact congrArg Subtype.val h
  exact (Nat.card_le_card_of_injective intoTorsion hinjective).trans
    (cyclicTwoTorsion_card_le period)

private theorem no_common_target {ω : K} (hc : ω ^ 3 = 1) (hc' : (ω + 1) ^ 3 = 1)
    (parameter : K) (m n : ℕ) (hm : 0 < m)
    (hfirst : (shifted parameter)^[m] 0 = ω) (hsecond : (shifted parameter)^[n] 1 = ω) :
    False := by
  let f := shifted parameter
  change f^[m] 0 = ω at hfirst
  change f^[n] 1 = ω at hsecond
  have htranslateOmega := iterate_add_shift parameter ω (fourth_eq_self hc)
  have htranslateOne := iterate_add_shift parameter 1 (one_pow 4)
  have htranslateOmegaOne := iterate_add_shift parameter (ω + 1) (fourth_eq_self hc')
  have htranslated : f^[n] 0 = ω + 1 := by
    apply CharTwo.eq_add_iff_add_eq.mpr
    calc
      f^[n] 0 + 1 = f^[n] (0 + 1) := (htranslateOne n 0).symm
      _ = ω := by simpa only [zero_add] using hsecond
  have hperiodic : Function.IsPeriodicPt f (m + m) 0 := by
    change f^[m + m] 0 = 0
    rw [Function.iterate_add_apply, hfirst]
    calc
      f^[m] ω = f^[m] (0 + ω) := by rw [zero_add]
      _ = f^[m] 0 + ω := htranslateOmega m 0
      _ = 0 := by rw [hfirst, CharTwo.add_self_eq_zero]
  have hperiod : 0 < Function.minimalPeriod f 0 :=
    Function.IsPeriodicPt.minimalPeriod_pos (Nat.add_pos_left hm m) hperiodic
  classical
  let : Finite (translationHits f) := translationHits_finite f hperiod
  let : Fintype (translationHits f) := Fintype.ofFinite _
  let a : translationHits f := ⟨ω, (mem_translationHits f ω).2
    ⟨htranslateOmega, m, hfirst⟩⟩
  let b : translationHits f := ⟨ω + 1, (mem_translationHits f (ω + 1)).2
    ⟨htranslateOmegaOne, n, htranslated⟩⟩
  have ha0 : a ≠ 0 := fun h => ne_zero_of_cube_eq_one hc (congrArg Subtype.val h)
  have hb0 : b ≠ 0 := fun h => ne_zero_of_cube_eq_one hc' (congrArg Subtype.val h)
  have hab : a ≠ b := by
    intro h
    have heq : ω = ω + 1 := congrArg Subtype.val h
    exact zero_ne_one (add_left_cancel ((add_zero ω).trans heq))
  have hsum : ((a + b : translationHits f) : K) = 1 :=
    CharTwo.add_cancel_left ω 1
  have hsum0 : a + b ≠ 0 := by
    intro h
    exact one_ne_zero (hsum.symm.trans (congrArg Subtype.val h))
  have hsuma : a + b ≠ a := fun h => hb0 (add_left_cancel (h.trans (add_zero a).symm))
  have hsumb : a + b ≠ b := fun h => ha0 (add_right_cancel (h.trans (zero_add b).symm))
  let witnesses : Finset (translationHits f) := {a + b, a, b, 0}
  have hcard : witnesses.card = 4 := by
    have hbmem : b ∉ ({0} : Finset (translationHits f)) := by
      simpa only [Finset.mem_singleton] using hb0
    have hamem : a ∉ ({b, 0} : Finset (translationHits f)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab, ha0⟩
    have hsummem : a + b ∉ ({a, b, 0} : Finset (translationHits f)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hsuma, hsumb, hsum0⟩
    change ({a + b, a, b, 0} : Finset (translationHits f)).card = 4
    rw [Finset.card_insert_of_notMem hsummem, Finset.card_insert_of_notMem hamem,
      Finset.card_insert_of_notMem hbmem, Finset.card_singleton]
  have hfour : 4 ≤ Nat.card (translationHits f) := by
    rw [Nat.card_eq_fintype_card, ← hcard]
    exact witnesses.card_le_univ
  exact (by decide : ¬ (4 : ℕ) ≤ 2) (hfour.trans (translationHits_card_le_two f hperiod))

/-- The degree-twelve counterexample refutes the universal positive answer. -/
theorem result : ¬ claim := by
  intro hclaim
  obtain ⟨ω, hω⟩ := exists_power_add_eq_one 2 (by decide)
  obtain ⟨hc, hc'⟩ := cube_values hω
  have hdegree : 2 ≤ g.natDegree := by
    rw [degree_g]
    decide
  have hinfinite := hclaim 2 g hdegree (g_not_additive hc hc') 0 1 ω
  obtain ⟨parameter, hparameter⟩ := hinfinite.nonempty
  change ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
    (shifted parameter)^[m] 0 = ω ∧ (shifted parameter)^[n] 1 = ω at hparameter
  obtain ⟨m, n, hm, _, hfirst, hsecond⟩ := hparameter
  exact no_common_target hc hc' parameter m n hm hfirst hsecond

end

end AsgarliGhiocaCommonTargetRefutation
