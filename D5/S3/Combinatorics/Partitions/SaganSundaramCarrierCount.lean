/- GID: D5/S3/Combinatorics/Partitions/SaganSundaramCarrierCount
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Binomial counts of carriers after cutting a partition. -/

import D5.S3.Combinatorics.Partitions.SaganSundaramPartitionCut

/-! Binomial regrouping of the signed ordered-partition split. -/

open Finset
open scoped BigOperators

namespace SaganMobius.CutChain

variable {α : Type*} [DecidableEq α] [Fintype α] {d m : ℕ} {s : Finset α} {a : α}

omit [Fintype α] in
/-- Count all possible left carriers by deleting the distinguished label and choosing
the remaining labels from the corresponding size slice. -/
private theorem sum_leftCarrier_choose (ha : a ∈ s) (hd : 0 < d) (hs : s.card = d * m)
    (f : ℕ → ℤ) [Fintype (LeftCarrier d s a)] :
    ∑ p : LeftCarrier d s a, f (p.val.card / d) =
      ∑ j ∈ Icc 1 m, ((d * m - 1).choose (d * j - 1) : ℤ) * f j := by
  classical
  let t := s.erase a
  have ht : t.card = d * m - 1 := by rw [card_erase_of_mem ha, hs]
  have hcard (j : ℕ) (hj : j ∈ Icc 1 m) (q : Finset α)
      (hq : q ∈ t.powersetCard (d * j - 1)) : (insert a q).card = d * j := by
    have hsub := (mem_powersetCard.mp hq).1
    rw [card_insert_of_notMem (fun h => notMem_erase a s (hsub h)),
      (mem_powersetCard.mp hq).2]
    have hpos := Nat.mul_pos hd (mem_Icc.mp hj).1
    omega
  let insertLeft (j : ℕ) (hj : j ∈ Icc 1 m) (q : Finset α)
      (hq : q ∈ t.powersetCard (d * j - 1)) : LeftCarrier d s a :=
    ⟨insert a q, mem_insert_self _ _,
      by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact ha
        · exact mem_of_mem_erase ((mem_powersetCard.mp hq).1 hx),
      by rw [hcard j hj q hq]; exact dvd_mul_right d j⟩
  have hdouble : ∑ j ∈ Icc 1 m, ∑ _q ∈ t.powersetCard (d * j - 1), f j =
      ∑ p : LeftCarrier d s a, f (p.val.card / d) := by
    rw [sum_sigma']
    apply sum_bij (fun (z : Σ _ : ℕ, Finset α) hz =>
      insertLeft z.1 (mem_sigma.mp hz).1 z.2 (mem_sigma.mp hz).2)
    · intros
      exact mem_univ _
    · rintro ⟨i, q⟩ hi ⟨j, r⟩ hj he
      have hqi := (mem_sigma.mp hi).2
      have hrj := (mem_sigma.mp hj).2
      have he' : insert a q = insert a r := congrArg Subtype.val he
      have hc := congrArg Finset.card he'
      rw [hcard i (mem_sigma.mp hi).1 q hqi, hcard j (mem_sigma.mp hj).1 r hrj] at hc
      have hij : i = j := Nat.eq_of_mul_eq_mul_left hd hc
      subst j
      have hqr := congrArg (fun p : Finset α => p.erase a) he'
      rw [erase_insert (fun h => notMem_erase a s ((mem_powersetCard.mp hqi).1 h)),
        erase_insert (fun h => notMem_erase a s ((mem_powersetCard.mp hrj).1 h))] at hqr
      exact Sigma.ext rfl (heq_of_eq hqr)
    · intro p _
      obtain ⟨j, hj⟩ := p.property.2.2
      have hjpos : 1 ≤ j := by
        have hp : 0 < p.val.card := card_pos.mpr ⟨a, p.property.1⟩
        apply Nat.one_le_iff_ne_zero.mpr
        intro he
        exact (Nat.ne_of_gt hp) (by simpa [he] using hj)
      have hjle : j ≤ m := by
        have hh := card_le_card p.property.2.1
        rw [hs, hj] at hh
        exact Nat.le_of_mul_le_mul_left hh hd
      have hq : p.val.erase a ∈ t.powersetCard (d * j - 1) := by
        refine mem_powersetCard.mpr ⟨erase_subset_erase _ p.property.2.1, ?_⟩
        rw [card_erase_of_mem p.property.1, hj]
      refine ⟨⟨j, p.val.erase a⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hjpos, hjle⟩, hq⟩,
        Subtype.ext ?_⟩
      exact insert_erase p.property.1
    · intro z hz
      change f z.1 = f ((insert a z.2).card / d)
      rw [hcard z.1 (mem_sigma.mp hz).1 z.2 (mem_sigma.mp hz).2,
        Nat.mul_comm d z.1, Nat.mul_div_cancel _ hd]
  rw [← hdouble]
  apply sum_congr rfl
  intro j _
  rw [sum_const, card_powersetCard, ht, nsmul_eq_mul]

/-- The exact recurrence once the left sum is identified with the unordered Möbius
number and both factors are expressed on carriers of canonical cardinality. -/
theorem recurrence_of_carrier_values (ha : a ∈ s) (hd : 0 < d) (hs : s.card = d * m)
    (u o : ℕ → ℤ)
    (hleft : ∀ p : LeftCarrier d s a, LastBlock.signedSum d p.val a = u (p.val.card / d))
    (hright : ∀ p : LeftCarrier d s a, number d (s \ p.val) = o (m - p.val.card / d)) :
    number d s =
      ∑ j ∈ Icc 1 m, ((d * m - 1).choose (d * j - 1) : ℤ) * u j * o (m - j) := by
  classical
  have hds : d ∣ s.card := hs.symm ▸ dvd_mul_right d m
  rw [number_split ha hds]
  simp only [hleft, hright]
  rw [sum_leftCarrier_choose ha hd hs (fun j => u j * o (m - j))]
  simp only [mul_assoc]

end SaganMobius.CutChain
