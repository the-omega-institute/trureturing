/- GID: D5/S3/Combinatorics/CyclicDifferenceSets/UnitExistence
   generality: I
   mirror-B: D5/B/S3/Combinatorics/CyclicDifferenceSets/UnitExistence
   mirror-E: none(waiver:symbolic-cyclic-difference-proof)
   anchors: []
   utility: none
   digest: Projection moments control residue-class counts and the number of units. -/

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace D5.S3.Combinatorics.CyclicDifferenceSets

section Projection

variable {v : ℕ} [NeZero v] {d : ℕ} [NeZero d]
variable {D : Finset (ZMod v)}

/-- The elements lying over a specified residue modulo a divisor of the modulus. -/
def residueFiber (D : Finset (ZMod v)) (hd : d ∣ v) (i : ZMod d) : Finset (ZMod v) :=
  D.filter fun x => ZMod.castHom hd (ZMod d) x = i

omit [NeZero d] in
private theorem projection_eq_zero_iff_dvd_val (hd : d ∣ v) (x : ZMod v) :
    ZMod.castHom hd (ZMod d) x = 0 ↔ d ∣ x.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [map_natCast, ZMod.natCast_eq_zero_iff]

private theorem projection_kernel_card (hd : d ∣ v) :
    (residueFiber univ hd 0).card = v / d := by
  have hdpos := Nat.pos_of_ne_zero (NeZero.ne d)
  have hdiv := Nat.div_mul_cancel hd
  rw [← Finset.card_range (v / d)]
  apply Finset.card_bij (fun x _ => x.val / d)
  · intro x hx
    apply Finset.mem_range.mpr
    exact (Nat.div_lt_iff_lt_mul hdpos).mpr (hdiv.symm ▸ x.val_lt)
  · intro x hx y hy hxy
    have hxdiv := (projection_eq_zero_iff_dvd_val hd x).mp (mem_filter.mp hx).2
    have hydiv := (projection_eq_zero_iff_dvd_val hd y).mp (mem_filter.mp hy).2
    have hval := congrArg (· * d) hxy
    rw [Nat.div_mul_cancel hxdiv, Nat.div_mul_cancel hydiv] at hval
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, hval]
  · intro n hn
    have hlt : n * d < v := hdiv ▸ Nat.mul_lt_mul_of_pos_right (mem_range.mp hn) hdpos
    have hval := ZMod.val_cast_of_lt (n := v) hlt
    exact ⟨(n * d : ℕ), mem_filter.mpr ⟨mem_univ _, by
      rw [projection_eq_zero_iff_dvd_val hd, hval]
      exact dvd_mul_left d n⟩, by rw [hval, Nat.mul_div_cancel _ hdpos]⟩

/-- The sum of squared projection counts is the number of ordered pairs with
difference in the kernel. The diagonal contributes all of `D`. -/
private theorem residueFiber_secondMoment
    (hD : ∀ z : ZMod v, z ≠ 0 → ∃! ab : ZMod v × ZMod v,
      ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1 - ab.2 = z) (hd : d ∣ v) :
    ∑ i : ZMod d, (residueFiber D hd i).card ^ 2 = D.card + (v / d - 1) := by
  let f := ZMod.castHom hd (ZMod d)
  let pairs := (D ×ˢ D).filter fun ab => f ab.1 = f ab.2
  have hsum : ∑ i : ZMod d, (residueFiber D hd i).card ^ 2 = pairs.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun ab : ZMod v × ZMod v => f ab.1)
      (t := univ) (fun _ _ => mem_univ _)]
    apply Finset.sum_congr rfl
    intro i _
    have heq : pairs.filter (fun ab => f ab.1 = i) =
        residueFiber D hd i ×ˢ residueFiber D hd i := by
      ext ⟨a, b⟩
      simp only [pairs, residueFiber, mem_filter, mem_product, f]
      grind
    rw [heq, card_product, pow_two]
  have hsplit : pairs.card = D.card +
      ((D.offDiag).filter fun ab => f ab.1 = f ab.2).card := by
    let diag := D.map ⟨fun a => (a, a), fun _ _ h => congrArg Prod.fst h⟩
    have hdj : Disjoint diag (D.offDiag.filter fun ab => f ab.1 = f ab.2) := by
      rw [Finset.disjoint_left]
      intro ab hab hab'
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hab
      exact (Finset.mem_offDiag.mp (mem_filter.mp hab').1).2.2 rfl
    have heq : pairs = diag ∪ (D.offDiag.filter fun ab => f ab.1 = f ab.2) := by
      ext ⟨a, b⟩
      simp only [pairs, mem_union, mem_filter, mem_product, mem_offDiag]
      by_cases h : a = b
      · subst b
        simp [diag]
        refine ⟨fun ha => ⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ => ?_⟩
        have hba' : b = a := congrArg Prod.fst hba
        exact hba' ▸ hb
      · have hnd : (a, b) ∉ diag := by
          intro hab
          obtain ⟨x, _, he⟩ := mem_map.mp hab
          exact h ((congrArg Prod.fst he).symm.trans (congrArg Prod.snd he))
        simp only [hnd, false_or]
        tauto
    rw [heq, card_union_of_disjoint hdj, card_map]
  have hoff : (D.offDiag.filter fun ab => f ab.1 = f ab.2).card =
      ((residueFiber univ hd 0).erase 0).card := by
    apply Finset.card_bij (fun ab _ => ab.1 - ab.2)
    · intro ab hab
      obtain ⟨hab, hf⟩ := mem_filter.mp hab
      exact mem_erase.mpr ⟨sub_ne_zero.mpr (mem_offDiag.mp hab).2.2,
        mem_filter.mpr ⟨mem_univ _, by change f (ab.1 - ab.2) = 0; rw [map_sub, hf, sub_self]⟩⟩
    · intro ab hab cd hcd he
      obtain ⟨ha, hb, hab'⟩ := mem_offDiag.mp (mem_filter.mp hab).1
      obtain ⟨hc, hd', _⟩ := mem_offDiag.mp (mem_filter.mp hcd).1
      obtain ⟨w, _, hw⟩ := hD (ab.1 - ab.2) (sub_ne_zero.mpr hab')
      exact (hw ab ⟨ha, hb, rfl⟩).trans (hw cd ⟨hc, hd', he.symm⟩).symm
    · intro z hz
      obtain ⟨hz0, hzf⟩ := mem_erase.mp hz
      obtain ⟨ab, ⟨ha, hb, hzab⟩, _⟩ := hD z hz0
      have hf : f z = 0 := (mem_filter.mp hzf).2
      refine ⟨ab, mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha, hb, ?_⟩, ?_⟩, hzab⟩
      · exact sub_ne_zero.mp (hzab ▸ hz0)
      · apply sub_eq_zero.mp
        rw [← map_sub, hzab, hf]
  rw [hsum, hsplit, hoff, card_erase_of_mem, projection_kernel_card]
  exact mem_filter.mpr ⟨mem_univ _, map_zero _⟩

private theorem residueFiber_centered_secondMoment {q : ℕ}
    (hv : v = q * q + q + 1) (hcard : D.card = q + 1)
    (hD : ∀ z : ZMod v, z ≠ 0 → ∃! ab : ZMod v × ZMod v,
      ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1 - ab.2 = z) (hd : d ∣ v) :
    ∑ i : ZMod d, ((residueFiber D hd i).card - (q + 1 : ℝ) / d) ^ 2 =
      (q : ℝ) * (1 - 1 / d) := by
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hdiv : (v : ℝ) / d = ((v / d : ℕ) : ℝ) := by
    apply (div_eq_iff (ne_of_gt hdpos)).mpr
    exact_mod_cast (Nat.div_mul_cancel hd).symm
  have hdivpos : 1 ≤ v / d := Nat.one_le_iff_ne_zero.mpr fun h => by
    exact NeZero.ne v (by simpa [h] using (Nat.div_mul_cancel hd).symm)
  have hs₀ : ∑ i : ZMod d, (residueFiber D hd i).card = D.card := by
    unfold residueFiber
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  have hs : ∑ i : ZMod d, ((residueFiber D hd i).card : ℝ) = (q + 1 : ℝ) := by
    exact_mod_cast hs₀.trans hcard
  have ht := congrArg (fun n : ℕ => (n : ℝ)) (residueFiber_secondMoment hD hd)
  push_cast [Nat.cast_sub hdivpos] at ht
  rw [hcard, Nat.cast_add, Nat.cast_one, ← hdiv] at ht
  calc
    _ = (∑ i : ZMod d, ((residueFiber D hd i).card : ℝ) ^ 2)
          - (2 * ((q + 1 : ℝ) / d)) * (∑ i : ZMod d, ((residueFiber D hd i).card : ℝ))
          + (d : ℝ) * ((q + 1 : ℝ) / d) ^ 2 := by
      let m : ℝ := (q + 1 : ℝ) / d
      rw [show (∑ i : ZMod d, ((residueFiber D hd i).card - m) ^ 2) =
          ∑ i : ZMod d, (((residueFiber D hd i).card : ℝ) ^ 2 -
            (2 * m) * (residueFiber D hd i).card + m ^ 2) by
        apply sum_congr rfl
        intro i _
        ring]
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, ZMod.card,
        nsmul_eq_mul]
    _ = _ := by
      rw [ht, hs, hv]
      push_cast
      field_simp
      ring

private theorem residueFiber_zero_discrepancy {q : ℕ}
    (hv : v = q * q + q + 1) (hcard : D.card = q + 1)
    (hD : ∀ z : ZMod v, z ≠ 0 → ∃! ab : ZMod v × ZMod v,
      ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1 - ab.2 = z) (hd : d ∣ v) :
    |(residueFiber D hd 0).card - (q + 1 : ℝ) / d| ≤
      (1 - 1 / d) * Real.sqrt q := by
  let e (i : ZMod d) : ℝ := (residueFiber D hd i).card - (q + 1 : ℝ) / d
  let rest := (univ : Finset (ZMod d)).erase 0
  have hd₁ : 1 ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hdpos : 0 < (d : ℝ) := by linarith
  have hq₀ : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hs₀ : ∑ i : ZMod d, (residueFiber D hd i).card = D.card := by
    unfold residueFiber
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  have hs : ∑ i : ZMod d, ((residueFiber D hd i).card : ℝ) = (q + 1 : ℝ) := by
    exact_mod_cast hs₀.trans hcard
  have he : ∑ i : ZMod d, e i = 0 := by
    simp only [e, sum_sub_distrib, hs, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
    ring
  have hrest : ∑ i ∈ rest, e i = -e 0 := by
    have h := sum_erase_add (univ : Finset (ZMod d)) e (mem_univ 0)
    rw [he] at h
    change (∑ i ∈ rest, e i) + e 0 = 0 at h
    linarith
  have hrest₂ : ∑ i ∈ rest, (e i) ^ 2 = (q : ℝ) * (1 - 1 / d) - (e 0) ^ 2 := by
    have h := sum_erase_add (univ : Finset (ZMod d)) (fun i => e i ^ 2) (mem_univ 0)
    rw [show (∑ i : ZMod d, e i ^ 2) = (q : ℝ) * (1 - 1 / d) from
      residueFiber_centered_secondMoment hv hcard hD hd] at h
    change (∑ i ∈ rest, e i ^ 2) + e 0 ^ 2 = _ at h
    linarith
  have hrcard : (rest.card : ℝ) = d - 1 := by
    rw [show rest.card = d - 1 by
      rw [show rest = univ.erase 0 from rfl, card_erase_of_mem (mem_univ (0 : ZMod d)),
        card_univ, ZMod.card]]
    simpa using (Nat.cast_sub (R := ℝ) (Nat.pos_of_ne_zero (NeZero.ne d)))
  have hc := sq_sum_le_card_mul_sum_sq (s := rest) (f := e)
  rw [hrest, hrest₂, hrcard, neg_sq] at hc
  have hratio : 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / d := by
    field_simp
  have hb : 0 ≤ 1 - 1 / (d : ℝ) := by
    rw [hratio]
    exact div_nonneg (sub_nonneg.mpr hd₁) hdpos.le
  change |e 0| ≤ _
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hb (Real.sqrt_nonneg _))).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt hq₀]
  rw [hratio] at hc ⊢
  have hcleared : (e 0)^2 * d ≤ ((d : ℝ) - 1) * ((q : ℝ) * (((d : ℝ) - 1) / d)) := by
    linarith
  calc
    _ ≤ (((d : ℝ) - 1) * ((q : ℝ) * (((d : ℝ) - 1) / d))) / d :=
      (le_div_iff₀ hdpos).mpr hcleared
    _ = _ := by ring

end Projection

section UnitCount

variable {v : ℕ} [NeZero v] {D : Finset (ZMod v)}
variable {q : ℕ}

private theorem isUnit_iff_no_prime_dvd (x : ZMod v) :
    IsUnit x ↔ ∀ p ∈ v.primeFactors, ¬ p ∣ x.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [ZMod.isUnit_iff_coprime]
  constructor
  · intro hc p hp hpx
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, (Nat.mem_primeFactors.mp hp).1, hpx, (Nat.mem_primeFactors.mp hp).2.1⟩) hc
  · intro h
    by_contra hc
    obtain ⟨p, hp, hpx, hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact h p (Nat.mem_primeFactors.mpr ⟨hp, hpv, NeZero.ne v⟩) hpx

private theorem abs_divisible_discrepancy
    (hv : v = q * q + q + 1) (hcard : D.card = q + 1)
    (hD : ∀ z : ZMod v, z ≠ 0 → ∃! ab : ZMod v × ZMod v,
      ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1 - ab.2 = z) {d : ℕ} (hd : d ∣ v) :
    |(D.filter fun x => d ∣ x.val).card - (q + 1 : ℝ) / d| ≤
      (1 - 1 / d) * Real.sqrt q := by
  have hdne : d ≠ 0 := fun h => NeZero.ne v (by simpa [h] using hd)
  let : NeZero d := ⟨hdne⟩
  simpa only [residueFiber, projection_eq_zero_iff_dvd_val] using
    residueFiber_zero_discrepancy hv hcard hD hd

/-- Inclusion–exclusion and the divisor discrepancy bound the number of units
from below using only finite residue counts. -/
theorem unit_count_lower
    (hv : v = q * q + q + 1) (hcard : D.card = q + 1)
    (hD : ∀ z : ZMod v, z ≠ 0 → ∃! ab : ZMod v × ZMod v,
      ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1 - ab.2 = z) :
    (q + 1 : ℝ) * (∏ p ∈ v.primeFactors, (1 - 1 / (p : ℝ))) -
        ((2 : ℝ) ^ v.primeFactors.card - 1) * Real.sqrt q ≤
      ((D.filter IsUnit).card : ℝ) := by
  classical
  let P := v.primeFactors
  let bad (p : ℕ) := (univ : Finset (ZMod v)).filter fun x => p ∣ x.val
  let prod (t : Finset ℕ) := ∏ p ∈ t, p
  let cnt (t : Finset ℕ) : ℝ := (D.filter fun x => prod t ∣ x.val).card
  let mean (t : Finset ℕ) : ℝ := (q + 1 : ℝ) / prod t
  let sign (t : Finset ℕ) : ℝ := (-1) ^ t.card
  let weight (x : ZMod v) : ℝ := if x ∈ D then 1 else 0
  have hsplit (t : Finset ℕ) (ht : t ⊆ P) : t.inf bad = univ.filter (fun x => prod t ∣ x.val) := by
    have hprime : (prod t).primeFactors = t :=
      Nat.primeFactors_prod fun p hp => (Nat.mem_primeFactors.mp (ht hp)).1
    ext x
    simp only [mem_inf, bad, mem_filter, mem_univ, true_and]
    by_cases hx : x.val = 0
    · simp [hx]
    · have hprod : prod t ∣ x.val ↔ t ⊆ x.val.primeFactors := by
        simpa only [hprime] using (Nat.prod_primeFactors_dvd_iff (n := prod t) hx)
      rw [hprod]
      exact ⟨fun h p hp => Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp (ht hp)).1, h p hp, hx⟩,
        fun h p hp => (Nat.mem_primeFactors.mp (h hp)).2.1⟩
  have hcount (s : Finset (ZMod v)) :
      ∑ x ∈ s, weight x = ((D ∩ s).card : ℝ) := by
    rw [show D ∩ s = s.filter (· ∈ D) by ext; simp [and_comm]]
    exact Finset.sum_boole _ _
  have hIE : ((D.filter IsUnit).card : ℝ) = ∑ t ∈ P.powerset, sign t * cnt t := by
    have h := Finset.inclusion_exclusion_sum_inf_compl P bad weight
    rw [hcount] at h
    rw [show D ∩ (P.inf fun p => (bad p)ᶜ) = D.filter IsUnit by
      ext x
      simp [mem_inf, bad, isUnit_iff_no_prime_dvd, P]] at h
    rw [h]
    apply sum_congr rfl
    intro t ht
    rw [hcount, hsplit t (mem_powerset.mp ht),
      show D ∩ (univ.filter fun x : ZMod v => prod t ∣ x.val) =
        D.filter (fun x => prod t ∣ x.val) by ext; simp]
    simp [zsmul_eq_mul, sign, cnt]
  have hExpected : (∑ t ∈ P.powerset, sign t * mean t) =
      (q + 1 : ℝ) * ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
    simp_rw [sub_eq_add_neg, prod_one_add, mul_sum]
    apply sum_congr rfl
    intro t _
    rw [prod_neg]
    simp only [sign, mean, prod, Nat.cast_prod, div_eq_mul_inv, ← prod_inv_distrib]
    ring_nf
  have hError : (∑ t ∈ P.powerset, sign t * (mean t - cnt t)) ≤
      ((2 : ℝ) ^ P.card - 1) * Real.sqrt q := by
    let subsets := P.powerset.erase ∅
    have he : sign ∅ * (mean ∅ - cnt ∅) = 0 := by
      simp [sign, mean, cnt, prod, hcard]
    rw [← sum_erase_add P.powerset _ (mem_powerset.mpr (empty_subset P)),
      he, add_zero]
    change (∑ t ∈ subsets, sign t * (mean t - cnt t)) ≤ _
    have hterms (t : Finset ℕ) (ht : t ∈ subsets) :
        sign t * (mean t - cnt t) ≤ Real.sqrt q := by
      have hsub : t ⊆ P := mem_powerset.mp (mem_erase.mp ht).2
      have hdvd : prod t ∣ v := (Finset.prod_dvd_prod_of_subset t P id hsub).trans
        (Nat.prod_primeFactors_dvd v)
      have h := abs_divisible_discrepancy hv hcard hD hdvd
      change |cnt t - mean t| ≤ _ at h
      calc
        _ ≤ |sign t * (mean t - cnt t)| := le_abs_self _
        _ = |cnt t - mean t| := by simp [sign, abs_mul, abs_pow, abs_sub_comm]
        _ ≤ _ := h.trans (by
          apply mul_le_of_le_one_left (Real.sqrt_nonneg _)
          exact sub_le_self _ (by positivity))
    calc
      _ ≤ ∑ _t ∈ subsets, Real.sqrt q := sum_le_sum hterms
      _ = _ := by
        rw [sum_const, nsmul_eq_mul]
        rw [show subsets.card = 2 ^ P.card - 1 by
          rw [card_erase_of_mem (mem_powerset.mpr (empty_subset P)), card_powerset]]
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 1 ≤ (2 : ℕ)))]
        push_cast
        rfl
  rw [← hExpected, hIE]
  simp_rw [mul_sub, sum_sub_distrib] at hError
  linarith

/-- The union bound, retaining the factor `1 - 1/p` in each prime's error term. -/
theorem exists_unit_of_prime_sum
    (hv : v = q * q + q + 1) (hcard : D.card = q + 1)
    (hD : ∀ z : ZMod v, z ≠ 0 → ∃! ab : ZMod v × ZMod v,
      ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1 - ab.2 = z)
    (hbound : let s := ∑ p ∈ v.primeFactors, (1 / (p : ℝ))
      (q + 1 : ℝ) * s + (v.primeFactors.card - s) * Real.sqrt q < q + 1) :
    ∃ x ∈ D, IsUnit x := by
  classical
  let P := v.primeFactors
  let bad (p : ℕ) := D.filter fun x => p ∣ x.val
  by_contra! hnone
  have hcover : P.biUnion bad = D := by
    ext x
    simp only [mem_biUnion, bad, mem_filter]
    exact ⟨fun ⟨p, _, hx, _⟩ => hx, fun hx => by
      have h := hnone x hx
      rw [isUnit_iff_no_prime_dvd] at h
      push Not at h
      obtain ⟨p, hp, hpx⟩ := h
      exact ⟨p, hp, hx, hpx⟩⟩
  have hc : ((D.card : ℕ) : ℝ) ≤ ∑ p ∈ P, ((bad p).card : ℝ) := by
    exact_mod_cast hcover ▸ (card_biUnion_le (s := P) (t := bad))
  have hb : ∑ p ∈ P, ((bad p).card : ℝ) ≤
      ∑ p ∈ P, ((q + 1 : ℝ) * (1 / p) + (1 - 1 / p) * Real.sqrt q) := by
    refine sum_le_sum fun p hp => ?_
    have h := abs_divisible_discrepancy hv hcard hD (Nat.mem_primeFactors.mp hp).2.1
    have hh := (abs_le.mp h).2
    change ((bad p).card : ℝ) - (q + 1 : ℝ) / p ≤ _ at hh
    rw [mul_one_div]
    linarith
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul,
    mul_one] at hb
  dsimp only at hbound
  rw [hcard, Nat.cast_add, Nat.cast_one] at hc
  exact (not_lt_of_ge (hc.trans hb)) hbound

end UnitCount
end D5.S3.Combinatorics.CyclicDifferenceSets
