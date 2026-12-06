/- GID: D5/S3/Combinatorics/Permutation/IncreasingRoots/FourPrimeClassification
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/IncreasingRoots/FourPrimeClassification
   mirror-E: none(waiver:general-structural-theorem)
   anchors: []
   utility: none
   digest: Realizes every proper-divisor upset at length four times an odd prime. -/

import D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Nat.Prime.Basic

/-! # Increasing-root profiles at four times an odd prime -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.IncreasingRoots.FourPrimeClassification

open private Shape Shape.mk Shape.length Shape.profile Shape.cutCount proper_mem
  shapePermutation shape_profile from
  D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification

private abbrev Proper (n k : ℕ) : Prop := 1 < k ∧ k < n ∧ k ∣ n

private theorem proper_iff {q k : ℕ} (hq : q.Prime) (hthree : 3 ≤ q) :
    Proper (4 * q) k ↔ k = 2 ∨ k = 4 ∨ k = q ∨ k = 2 * q := by
  constructor
  · rintro ⟨hk, hkn, hd⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    have hale := Nat.le_of_dvd (by decide : 0 < 4) ha
    have ha' : a = 1 ∨ a = 2 ∨ a = 4 := by
      have hapos := Nat.pos_of_dvd_of_pos ha (by decide)
      have hc : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;> norm_num at *
    rcases (Nat.dvd_prime hq).mp hb with rfl | rfl <;>
      rcases ha' with rfl | rfl | rfl <;> simp_all
  · rintro (he | he | he | he) <;> subst k
    · exact ⟨by omega, by omega, ⟨2 * q, by omega⟩⟩
    · exact ⟨by omega, by omega, dvd_mul_right 4 q⟩
    · exact ⟨by omega, by omega, dvd_mul_left q 4⟩
    · exact ⟨by omega, by omega, ⟨2, by omega⟩⟩

private theorem realize_shape {n : ℕ} (hn : 0 < n) (U : Set ℕ)
    (hU : U ⊆ {k | Proper n k}) (w : Shape) (hw : Shape.length w = n)
    (hscore : ∀ k, Proper n k → (Shape.cutCount w (n / k) ≤ k ↔ k ∈ U)) :
    ∃ π : Equiv.Perm (Fin n), RootProfile π = U := by
  refine ⟨shapePermutation n w hw, ?_⟩
  rw [shape_profile hn w hw]
  ext k
  change (k ∈ Shape.profile n w) ↔ k ∈ U
  have hfilter : k ∈ Shape.profile n w ↔ Proper n k ∧ Shape.cutCount w (n / k) ≤ k := by
    simp only [Shape.profile, List.mem_filter, decide_eq_true_eq, proper_mem, Proper]
  rw [hfilter]
  exact ⟨fun h => (hscore k h.1).mp h.2, fun h => ⟨hU h, (hscore k (hU h)).mpr h⟩⟩

private theorem realize_principal {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ∣ n)
    (U : Set ℕ) (hU : U ⊆ {k | Proper n k})
    (hprincipal : ∀ k, Proper n k → (d ∣ k ↔ k ∈ U)) :
    ∃ π : Equiv.Perm (Fin n), RootProfile π = U := by
  let w := Shape.mk (List.replicate d (n / d)) 0
  have hwidth := Nat.mul_div_cancel' hdn
  have hw : Shape.length w = n := by simpa [w, Shape.length] using hwidth
  apply realize_shape hn U hU w hw
  intro k hk
  rw [← hprincipal k hk]
  have ht := Nat.mul_div_cancel' hk.2.2
  have htpos : 0 < n / k := by
    apply Nat.pos_of_ne_zero
    intro h
    simp [h] at ht
    exact hn.ne' ht.symm
  let c := (n / d) ⌈/⌉ (n / k)
  have hc : n / d ≤ (n / k) * c := (ceilDiv_le_iff_le_mul htpos).mp le_rfl
  have hbound : k ≤ d * c := by
    refine Nat.le_of_mul_le_mul_left ?_ htpos
    calc
        (n / k) * k = n := by simpa [Nat.mul_comm] using ht
        _ = d * (n / d) := hwidth.symm
        _ ≤ d * ((n / k) * c) := Nat.mul_le_mul_left d hc
        _ = (n / k) * (d * c) := by ac_rfl
  change Shape.cutCount w (n / k) ≤ k ↔ d ∣ k
  simp only [Shape.cutCount, w, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
  change d * c ≤ k ↔ d ∣ k
  constructor
  · intro h
    exact ⟨c, Nat.le_antisymm hbound h⟩
  · rintro ⟨m, hm⟩
    have hsize : n / d = (n / k) * m := by
      apply Nat.eq_of_mul_eq_mul_left hd
      calc
        d * (n / d) = n := hwidth
        _ = k * (n / k) := ht.symm
        _ = (d * m) * (n / k) := congrArg (· * (n / k)) hm
        _ = d * ((n / k) * m) := by ac_rfl
    have hcm : c ≤ m := (ceilDiv_le_iff_le_mul htpos).mpr hsize.le
    rw [hm]
    exact Nat.mul_le_mul_left d hcm

private theorem ceil_eq {a t c : ℕ} (ht : 0 < t)
    (hlo : t * (c - 1) < a) (hhi : a ≤ t * c) : a ⌈/⌉ t = c := by
  apply Nat.le_antisymm ((ceilDiv_le_iff_le_mul ht).mpr hhi)
  by_contra! h
  exact (not_le_of_gt hlo) ((ceilDiv_le_iff_le_mul ht).mp (by omega))

private theorem realize_two_blocks {q a b tail : ℕ} (hthree : 3 ≤ q)
    (hq : q.Prime) (U : Set ℕ) (hU : U ⊆ {k | Proper (4 * q) k})
    (hlen : a + b + tail = 4 * q)
    (h2 : (a ⌈/⌉ (2 * q)) + (b ⌈/⌉ (2 * q)) ≤ 2 ↔ 2 ∈ U)
    (h4 : (a ⌈/⌉ q) + (b ⌈/⌉ q) ≤ 4 ↔ 4 ∈ U)
    (hq' : (a ⌈/⌉ 4) + (b ⌈/⌉ 4) ≤ q ↔ q ∈ U)
    (h2q : (a ⌈/⌉ 2) + (b ⌈/⌉ 2) ≤ 2 * q ↔ 2 * q ∈ U) :
    ∃ π : Equiv.Perm (Fin (4 * q)), RootProfile π = U := by
  have hqpos : 0 < q := by omega
  have hdiv4 : 4 * q / 4 = q := by omega
  have hdiv2 : 4 * q / 2 = 2 * q := by omega
  have hdivq : 4 * q / q = 4 := Nat.mul_div_cancel _ hqpos
  have hdiv2q : 4 * q / (2 * q) = 2 := by
    rw [show 4 * q = 2 * (2 * q) by omega, Nat.mul_div_cancel _ (by omega)]
  refine realize_shape (by omega) U hU (Shape.mk [a, b] tail) (by simpa [Shape.length]) ?_
  intro k hk
  rcases (proper_iff hq hthree).mp hk with rfl | rfl | rfl | rfl
  · simpa [Shape.cutCount, Nat.ceilDiv_eq_add_pred_div, hdiv2] using h2
  · simpa [Shape.cutCount, Nat.ceilDiv_eq_add_pred_div, hdiv4] using h4
  · simpa [Shape.cutCount, Nat.ceilDiv_eq_add_pred_div, hdivq] using hq'
  · simpa [Shape.cutCount, Nat.ceilDiv_eq_add_pred_div, hdiv2q] using h2q

private theorem realize_four_prime_double_prime {q : ℕ} (hq : q.Prime) (hthree : 3 ≤ q)
    (hodd : Odd q) (U : Set ℕ) (hU : U ⊆ {k | Proper (4 * q) k})
    (h2 : 2 ∉ U) (h4 : 4 ∈ U) (hprime : q ∈ U) (hdouble : 2 * q ∈ U) :
    ∃ π : Equiv.Perm (Fin (4 * q)), RootProfile π = U := by
  refine realize_two_blocks hthree hq U hU (a := 2 * q + 1) (b := 1) (tail := 2 * q - 2)
    (by omega) ?_ ?_ ?_ ?_
  · have ha : (2 * q + 1) ⌈/⌉ (2 * q) = 2 :=
      ceil_eq (by omega) (by omega) (by omega)
    have hb : 1 ⌈/⌉ (2 * q) = 1 :=
      ceil_eq (by omega) (by omega) (by omega)
    norm_num [ha, hb, h2]
  · have ha : (2 * q + 1) ⌈/⌉ q = 3 :=
      ceil_eq (by omega) (by omega) (by omega)
    have hb : 1 ⌈/⌉ q = 1 :=
      ceil_eq (by omega) (by omega) (by omega)
    norm_num [ha, hb, h4]
  · obtain ⟨r, hr⟩ := hodd
    have hcount : ((2 * q + 1) ⌈/⌉ 4) + (1 ⌈/⌉ 4) = (q + 3) / 2 := by
      simp only [Nat.ceilDiv_eq_add_pred_div]
      omega
    exact iff_of_true (by rw [hcount]; omega) hprime
  · have hcount : ((2 * q + 1) ⌈/⌉ 2) + (1 ⌈/⌉ 2) = q + 2 := by
      simp only [Nat.ceilDiv_eq_add_pred_div]
      omega
    exact iff_of_true (by rw [hcount]; omega) hdouble

private theorem realize_four_double_prime {q : ℕ} (hq : q.Prime) (hthree : 3 ≤ q)
    (hodd : Odd q) (U : Set ℕ) (hU : U ⊆ {k | Proper (4 * q) k})
    (h2 : 2 ∉ U) (h4 : 4 ∈ U) (hprime : q ∉ U) (hdouble : 2 * q ∈ U) :
    ∃ π : Equiv.Perm (Fin (4 * q)), RootProfile π = U := by
  let a := if q % 4 = 1 then 3 * q - 1 else 3 * q
  let b := if q % 4 = 1 then q else q - 1
  have hlen : a + b + 1 = 4 * q := by
    dsimp [a, b]
    split <;> omega
  have ha : 2 * q < a ∧ a ≤ 3 * q := by
    dsimp [a]
    split <;> omega
  have hb : 0 < b ∧ b ≤ q := by
    dsimp [b]
    split <;> omega
  refine realize_two_blocks hthree hq U hU hlen ?_ ?_ ?_ ?_
  · have hca : a ⌈/⌉ (2 * q) = 2 := ceil_eq (by omega) (by have := ha.1; omega)
      (by have := ha.2; omega)
    have hcb : b ⌈/⌉ (2 * q) = 1 := ceil_eq (by omega) (by have := hb.1; omega)
      (by have := hb.2; omega)
    norm_num [hca, hcb, h2]
  · have hca : a ⌈/⌉ q = 3 := ceil_eq (by omega) (by have := ha.1; omega) (by have := ha.2; omega)
    have hcb : b ⌈/⌉ q = 1 := ceil_eq (by omega) (by have := hb.1; omega) (by simpa using hb.2)
    norm_num [hca, hcb, h4]
  · obtain ⟨r, hr⟩ := hodd
    have hcount : (a ⌈/⌉ 4) + (b ⌈/⌉ 4) = q + 1 := by
      simp only [Nat.ceilDiv_eq_add_pred_div, a, b]
      split <;> omega
    exact iff_of_false (by rw [hcount]; omega) hprime
  · obtain ⟨r, hr⟩ := hodd
    have hcount : (a ⌈/⌉ 2) + (b ⌈/⌉ 2) = 2 * q := by
      simp only [Nat.ceilDiv_eq_add_pred_div, a, b]
      split <;> omega
    exact iff_of_true (hcount.le) hdouble

/-- At four times any odd prime, every proper-divisor upset occurs as an exact profile. -/
theorem all_upsets_four_mul_prime {q : ℕ} (hq : q.Prime) (hodd : Odd q)
    {U : Set ℕ} (hU : ExactClassification.ProperDivisorUpset (4 * q) U) :
    ∃ π : Equiv.Perm (Fin (4 * q)), RootProfile π = U := by
  obtain ⟨r, hr⟩ := hodd
  have hthree : 3 ≤ q := by have := hq.two_le; omega
  have hn : 0 < 4 * q := by omega
  have hk2 := (proper_iff hq hthree (k := 2)).mpr (Or.inl rfl)
  have hk4 := (proper_iff hq hthree (k := 4)).mpr (Or.inr (Or.inl rfl))
  have hkq := (proper_iff hq hthree (k := q)).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hk2q := (proper_iff hq hthree (k := 2 * q)).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have h2q : 2 ∣ 2 * q := dvd_mul_right 2 q
  have hqq : q ∣ 2 * q := dvd_mul_left q 2
  have htwoPrime : ¬ 2 ∣ q := by rintro ⟨z, hz⟩; omega
  have hfourPrime : ¬ 4 ∣ q := fun h => htwoPrime (dvd_trans (by decide : 2 ∣ 4) h)
  have hfourDouble : ¬ 4 ∣ 2 * q := by rintro ⟨z, hz⟩; omega
  have hprimeTwo : ¬ q ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hprimeFour : ¬ q ∣ 4 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 4) h
    have he : q = 3 := by omega
    exact (by decide : ¬ 3 ∣ 4) (he ▸ h)
  have hdoubleTwo : ¬ 2 * q ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hdoubleFour : ¬ 2 * q ∣ 4 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hdoublePrime : ¬ 2 * q ∣ q := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  by_cases h2 : 2 ∈ U
  · have h4 := hU.2 h2 hk4 (by decide : 2 ∣ 4)
    have hdouble := hU.2 h2 hk2q h2q
    by_cases hprime : q ∈ U
    · refine realize_principal hn (d := 1) (by decide) (one_dvd _) U hU.1 ?_
      intro k hk
      rcases (proper_iff hq hthree).mp hk with rfl | rfl | rfl | rfl <;>
        simp [h2, h4, hprime, hdouble]
    · refine realize_principal hn (by decide) hk2.2.2 U hU.1 ?_
      intro k hk
      rcases (proper_iff hq hthree).mp hk with rfl | rfl | rfl | rfl <;>
        simp [h2, h4, hprime, hdouble, htwoPrime, h2q]
  · by_cases h4 : 4 ∈ U
    · by_cases hprime : q ∈ U
      · exact realize_four_prime_double_prime hq hthree ⟨r, hr⟩ U hU.1 h2 h4 hprime
          (hU.2 hprime hk2q hqq)
      · by_cases hdouble : 2 * q ∈ U
        · exact realize_four_double_prime hq hthree ⟨r, hr⟩ U hU.1 h2 h4 hprime hdouble
        · refine realize_principal hn (by decide) hk4.2.2 U hU.1 ?_
          intro k hk
          rcases (proper_iff hq hthree).mp hk with rfl | rfl | rfl | rfl <;>
            simp [h2, h4, hprime, hdouble, hfourPrime, hfourDouble]
    · by_cases hprime : q ∈ U
      · have hdouble := hU.2 hprime hk2q hqq
        refine realize_principal hn (by omega) hkq.2.2 U hU.1 ?_
        intro k hk
        rcases (proper_iff hq hthree).mp hk with rfl | rfl | rfl | rfl <;>
          simp [h2, h4, hprime, hdouble, hprimeTwo, hprimeFour, hqq]
      · by_cases hdouble : 2 * q ∈ U
        · refine realize_principal hn (by omega) hk2q.2.2 U hU.1 ?_
          intro k hk
          rcases (proper_iff hq hthree).mp hk with rfl | rfl | rfl | rfl <;>
            simp [h2, h4, hprime, hdouble, hdoubleTwo, hdoubleFour, hdoublePrime]
        · refine realize_principal hn (by omega) (dvd_refl (4 * q)) U hU.1 ?_
          intro k hk
          have hnok : ¬ 4 * q ∣ k := fun h => by
            have := Nat.le_of_dvd (by have := hk.1; omega) h
            have := hk.2.1
            omega
          rcases (proper_iff hq hthree).mp hk with rfl | rfl | rfl | rfl <;>
            simp [h2, h4, hprime, hdouble, hnok]

end D5.S3.Combinatorics.Permutation.IncreasingRoots.FourPrimeClassification
