/- GID: D5/S3/Combinatorics/Partitions/DeWittKeith/NormParity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/DeWittKeith/NormParity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Multiplication by three doubles the positive norm-representation count under the stated hypotheses. -/

import D5.S3.Combinatorics.Partitions.DeWittKeith.MixedSizeParity

/-!
# Parity of the norm count at 3q

When 3 does not divide q, signed representations of 3q fall into two
classes according to whether their coordinates agree modulo three.
Negating the second coordinate exchanges these classes. The class with
equal residues is the image of signed representations of q under
(a, b) ↦ (a - 2b, a + b).
-/

namespace D5.S3.Combinatorics.Partitions.DeWittKeith

private def SignedRep (M : ℕ) := {xy : ℤ × ℤ // xy.1 ^ 2 + 2 * xy.2 ^ 2 = (M : ℤ)}

private def withSign (b : Bool) (a : ℕ) : ℤ := if b then -(a : ℤ) else a

private theorem withSign_sq (b : Bool) (a : ℕ) : withSign b a ^ 2 = (a : ℤ) ^ 2 := by
  cases b <;> simp [withSign]

private theorem natAbs_sq (z : ℤ) : (z.natAbs : ℤ) ^ 2 = z ^ 2 := by
  rw [Int.natCast_natAbs, sq_abs]

private theorem withSign_natAbs (z : ℤ) : withSign (decide (z < 0)) z.natAbs = z := by
  unfold withSign
  rw [Int.natCast_natAbs]
  split
  · rename_i h
    rw [abs_of_neg (of_decide_eq_true h), neg_neg]
  · rename_i h
    rw [abs_of_nonneg (by have := of_decide_eq_false (Bool.eq_false_iff.mpr h); omega)]

private theorem withSign_abs (b : Bool) (a : ℕ) : (withSign b a).natAbs = a := by
  cases b <;> simp [withSign]

private theorem withSign_lt (b : Bool) {a : ℕ} (ha : 0 < a) :
    decide (withSign b a < 0) = b := by
  cases b <;> simp [withSign, ha]

private def signedRepEquiv {M : ℕ}
    (hne : ∀ x : SignedRep M, x.val.1 ≠ 0 ∧ x.val.2 ≠ 0) :
    SignedRep M ≃ Bool × Bool × NormRep M where
  toFun x := ⟨decide (x.val.1 < 0), decide (x.val.2 < 0),
    ⟨(x.val.1.natAbs, x.val.2.natAbs), Int.natAbs_pos.mpr (hne x).1,
      Int.natAbs_pos.mpr (hne x).2, by
        have h := x.property
        have ha := natAbs_sq x.val.1
        have hb := natAbs_sq x.val.2
        exact_mod_cast (show (x.val.1.natAbs : ℤ) ^ 2 + 2 * (x.val.2.natAbs : ℤ) ^ 2 =
          (M : ℤ) by rw [ha, hb, h])⟩⟩
  invFun x := ⟨(withSign x.1 x.2.2.val.1, withSign x.2.1 x.2.2.val.2), by
    rw [withSign_sq, withSign_sq]
    exact_mod_cast x.2.2.property.2.2⟩
  left_inv x := Subtype.ext (Prod.ext (withSign_natAbs _) (withSign_natAbs _))
  right_inv x := by
    apply Prod.ext
    · exact withSign_lt _ x.2.2.property.1
    · apply Prod.ext
      · exact withSign_lt _ x.2.2.property.2.1
      · exact Subtype.ext (Prod.ext (withSign_abs _ _) (withSign_abs _ _))

private theorem signedRep_card {M : ℕ}
    (hne : ∀ x : SignedRep M, x.val.1 ≠ 0 ∧ x.val.2 ≠ 0) :
    Nat.card (SignedRep M) = 4 * Nat.card (NormRep M) := by
  rw [Nat.card_congr (signedRepEquiv hne), Nat.card_prod, Nat.card_prod]
  simp
  omega

private theorem signedRep_ne {q : ℕ} (hq : q % 2 = 1) (hns : ∀ a : ℕ, a ^ 2 ≠ q)
    (x : SignedRep q) : x.val.1 ≠ 0 ∧ x.val.2 ≠ 0 := by
  have hw := x.property
  constructor
  · intro hx
    rw [hx, zero_pow (by decide : 2 ≠ 0), zero_add] at hw
    omega
  · intro hy
    rw [hy, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, ← natAbs_sq] at hw
    exact hns _ (by exact_mod_cast hw)

private theorem mod3_cases {q : ℕ} (hq : q % 3 ≠ 0) (x : SignedRep (3 * q)) :
    x.val.1 % 3 ≠ 0 ∧ x.val.2 % 3 ≠ 0 ∧
      (x.val.1 % 3 = x.val.2 % 3 ∨ (x.val.1 + x.val.2) % 3 = 0) := by
  have hw := x.property
  push_cast at hw
  have hmod := congrArg (· % (3 : ℤ)) hw
  change (x.val.1 ^ 2 + 2 * x.val.2 ^ 2) % 3 = (3 * (q : ℤ)) % 3 at hmod
  rw [Int.add_emod, Int.mul_emod 2, pow_two, pow_two,
    Int.mul_emod x.val.1 x.val.1, Int.mul_emod x.val.2 x.val.2, Int.mul_emod 3] at hmod
  have hres (a : ℤ) : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hzero : x.val.1 % 3 = 0 ↔ x.val.2 % 3 = 0 := by
    rcases hres x.val.1 with ha | ha | ha <;> rcases hres x.val.2 with hb | hb | hb <;>
      norm_num [ha, hb] at hmod <;> norm_num [ha, hb]
  have ha : x.val.1 % 3 ≠ 0 := by
    intro ha
    have hb := hzero.mp ha
    obtain ⟨a, ha'⟩ := Int.dvd_of_emod_eq_zero ha
    obtain ⟨b, hb'⟩ := Int.dvd_of_emod_eq_zero hb
    rw [ha', hb'] at hw
    have he : 3 * ((q : ℤ) - 3 * (a ^ 2 + 2 * b ^ 2)) = 0 := by
      linear_combination -hw
    exact hq (by omega)
  refine ⟨ha, ha ∘ hzero.mpr, ?_⟩
  rw [Int.add_emod]
  have hb := ha ∘ hzero.mpr
  omega

private abbrev SameModThree (M : ℕ) :=
  {x : SignedRep M // x.val.1 % 3 = x.val.2 % 3}

private def flipSecond {M : ℕ} (x : SignedRep M) : SignedRep M :=
  ⟨(x.val.1, -x.val.2), by simpa using x.property⟩

private theorem flipSecond_sq {M : ℕ} (x : SignedRep M) :
    flipSecond (flipSecond x) = x :=
  Subtype.ext (Prod.ext rfl (neg_neg _))

private theorem flipSecond_iff {q : ℕ} (hq : q % 3 ≠ 0) (x : SignedRep (3 * q)) :
    (flipSecond x).val.1 % 3 = (flipSecond x).val.2 % 3 ↔ ¬x.val.1 % 3 = x.val.2 % 3 := by
  have ⟨ha, hb, hcases⟩ := mod3_cases hq x
  change x.val.1 % 3 = (-x.val.2) % 3 ↔ _
  rw [Int.neg_emod]
  omega

private def oppositeModThreeEquiv {q : ℕ} (hq : q % 3 ≠ 0) :
    {x : SignedRep (3 * q) // ¬x.val.1 % 3 = x.val.2 % 3} ≃ SameModThree (3 * q) where
  toFun x := ⟨flipSecond x.val, (flipSecond_iff hq x.val).mpr x.property⟩
  invFun x := ⟨flipSecond x.val, by
    apply (flipSecond_iff hq (flipSecond x.val)).mp
    simpa only [flipSecond_sq] using x.property⟩
  left_inv x := Subtype.ext (flipSecond_sq x.val)
  right_inv x := Subtype.ext (flipSecond_sq x.val)

private def splitThree {q : ℕ} : SignedRep q ≃ SameModThree (3 * q) where
  toFun x := by
    obtain ⟨⟨a, b⟩, h⟩ := x
    change a ^ 2 + 2 * b ^ 2 = (q : ℤ) at h
    refine ⟨⟨(a - 2 * b, a + b), ?_⟩, ?_⟩
    · change (a - 2 * b) ^ 2 + 2 * (a + b) ^ 2 = ((3 * q : ℕ) : ℤ)
      push_cast
      linear_combination 3 * h
    · change (a - 2 * b) % 3 = (a + b) % 3
      omega
  invFun x := by
    obtain ⟨⟨⟨a, b⟩, h⟩, hm⟩ := x
    change a ^ 2 + 2 * b ^ 2 = ((3 * q : ℕ) : ℤ) at h
    change a % 3 = b % 3 at hm
    have ha : 3 * ((a + 2 * b) / 3) = a + 2 * b := by omega
    have hb : 3 * ((b - a) / 3) = b - a := by omega
    refine ⟨((a + 2 * b) / 3, (b - a) / 3), ?_⟩
    change ((a + 2 * b) / 3) ^ 2 + 2 * ((b - a) / 3) ^ 2 = (q : ℤ)
    push_cast at h
    have h9 : (9 : ℤ) * (((a + 2 * b) / 3) ^ 2 + 2 * ((b - a) / 3) ^ 2 - q) = 0 := by
      linear_combination 3 * h + ha * (3 * ((a + 2 * b) / 3) + a + 2 * b) +
        2 * hb * (3 * ((b - a) / 3) + b - a)
    omega
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · change ((x.val.1 - 2 * x.val.2) + 2 * (x.val.1 + x.val.2)) / 3 = x.val.1
      omega
    · change ((x.val.1 + x.val.2) - (x.val.1 - 2 * x.val.2)) / 3 = x.val.2
      omega
  right_inv x := by
    have hm := x.property
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · change (x.val.val.1 + 2 * x.val.val.2) / 3 - 2 * ((x.val.val.2 - x.val.val.1) / 3) = x.val.val.1
      omega
    · change (x.val.val.1 + 2 * x.val.val.2) / 3 + (x.val.val.2 - x.val.val.1) / 3 = x.val.val.2
      omega

/-- Multiplication by the two conjugate factors of 3 doubles the positive norm count. -/
theorem normRep_card_three_mul {q : ℕ} (hq : q % 2 = 1) (h3 : q % 3 ≠ 0)
    (hns : ∀ a : ℕ, a ^ 2 ≠ q) :
    Nat.card (NormRep (3 * q)) = 2 * Nat.card (NormRep q) := by
  have hne (x : SignedRep (3 * q)) : x.val.1 ≠ 0 ∧ x.val.2 ≠ 0 := by
    obtain ⟨h₁, h₂, _⟩ := mod3_cases h3 x
    exact ⟨fun h => h₁ (by simp [h]), fun h => h₂ (by simp [h])⟩
  have : Finite (SignedRep (3 * q)) := Finite.of_equiv _ (signedRepEquiv hne).symm
  let e := Equiv.sumCompl (fun x : SignedRep (3 * q) => x.val.1 % 3 = x.val.2 % 3)
  have h := Nat.card_congr (e.symm.trans
    (Equiv.sumCongr splitThree.symm ((oppositeModThreeEquiv h3).trans splitThree.symm)))
  have : Finite (SignedRep q) := Finite.of_equiv _ (signedRepEquiv (signedRep_ne hq hns)).symm
  rw [Nat.card_sum, signedRep_card hne, signedRep_card (signedRep_ne hq hns)] at h
  omega

end D5.S3.Combinatorics.Partitions.DeWittKeith
