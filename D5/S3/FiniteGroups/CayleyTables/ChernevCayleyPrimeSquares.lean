/- GID: D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquares
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquares
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Determine the exact minima at orders 49, 121 and 289. -/

import D5.S3.FiniteGroups.CayleyTables.ChernevCayleyPrimeSquareLowerBound

/-! # Exact minimum identifying fillings at orders 49, 121 and 289

Explicit addition chains ending at `p + 1` force the element with label 1
to have order `p²` in every realization. The prime-square lower bound
establishes optimality of these fillings.
-/

set_option autoImplicit false

namespace ChernevCayley

private def fillingOfAddCells {n : ℕ} [NeZero n] (cells : Finset (Cell (Label n)))
    (hadd : ∀ c ∈ cells, c.1 + c.2.1 = c.2.2) : Filling n where
  cells := cells
  functional := fun hi hj => (hadd _ hi).symm.trans (hadd _ hj)

private theorem realizes_fillingOfAddCells {n : ℕ} [NeZero n]
    (cells : Finset (Cell (Label n))) (hadd : ∀ c ∈ cells, c.1 + c.2.1 = c.2.2) :
    Realizes (fillingOfAddCells cells hadd) (Multiplicative (ZMod n)) := by
  let e := ZMod.finEquiv n
  refine ⟨e.toEquiv.trans Multiplicative.ofAdd, fun c hc => ?_⟩
  change e c.1 + e c.2.1 = e c.2.2
  rw [← map_add, hadd c hc]

private theorem power_of_cell {n : ℕ} {P : Filling n} {G : Type} [Group G]
    {e : Label n ≃ G} (he : ∀ c ∈ P.cells, e c.1 * e c.2.1 = e c.2.2)
    {i j k : Label n} (hc : (i, j, k) ∈ P.cells) {x : G} {s t : ℕ}
    (hi : x ^ s = e i) (hj : x ^ t = e j) : x ^ (s + t) = e k := by
  rw [pow_add, hi, hj]
  exact he _ hc

private theorem identifies_of_power_label {p : ℕ} (hp : p.Prime) {P : Filling (p ^ 2)}
    (hcyclic : Realizes P (Multiplicative (ZMod (p ^ 2))))
    {first last : Label (p ^ 2)} (hdistinct : last ≠ first)
    (hpower : ∀ (G : Type) [Group G] (e : Label (p ^ 2) ≃ G),
      (∀ c ∈ P.cells, e c.1 * e c.2.1 = e c.2.2) →
      e first ^ (p + 1) = e last) : Identifies P := by
  have cyclic {G : Type} [Group G] : Realizes P G → IsCyclic G := by
    rintro ⟨e, he⟩
    have hpow : e first ^ p ≠ 1 := by
      intro h
      apply hdistinct
      apply e.injective
      rw [← hpower G e he, pow_succ, h, one_mul]
    let : Finite G := Finite.of_equiv _ e
    have hcard : Nat.card G = p ^ 2 := by
      simpa using (Nat.card_congr e).symm
    have hdvd : orderOf (e first) ∣ p ^ 2 := by
      simpa only [hcard] using orderOf_dvd_natCard (e first)
    obtain ⟨j, hj, horder⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hj₂ : j = 2 := by
      by_contra hj₂
      have hj₁ : j ≤ 1 := by omega
      apply hpow
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [horder]
      simpa only [pow_one] using pow_dvd_pow p hj₁
    exact isCyclic_of_orderOf_eq_card (e first) (by rw [horder, hj₂, hcard])
  refine ⟨⟨_, inferInstance, hcyclic⟩, ?_⟩
  intro G H _ _ hG hH
  let : IsCyclic G := cyclic hG
  let : IsCyclic H := cyclic hH
  obtain ⟨eG, _⟩ := hG
  obtain ⟨eH, _⟩ := hH
  exact ⟨mulEquivOfCyclicCardEq (Nat.card_congr (eG.symm.trans eH))⟩

private def threeCells49 : Filling 49 :=
  fillingOfAddCells {(1, 1, 2), (2, 2, 4), (4, 4, 8)} (by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> decide)

private theorem threeCells49_identifies : Identifies threeCells49 := by
  apply identifies_of_power_label (p := 7) (by decide)
    (show Realizes threeCells49 (Multiplicative (ZMod 49)) from
      realizes_fillingOfAddCells _ _) (first := 1) (last := 8) (by decide)
  intro G _ e he
  have h₁ : e 1 ^ 1 = e 1 := pow_one _
  have h₂ : e 1 ^ 2 = e 2 := power_of_cell he (by decide) h₁ h₁
  have h₄ : e 1 ^ 4 = e 4 := power_of_cell he (by decide) h₂ h₂
  change e 1 ^ (4 + 4) = e 8
  exact power_of_cell he (by decide) h₄ h₄

private def fourCells121 : Filling 121 :=
  fillingOfAddCells {(1, 1, 2), (2, 1, 3), (3, 3, 6), (6, 6, 12)} (by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> decide)

private theorem fourCells121_identifies : Identifies fourCells121 := by
  apply identifies_of_power_label (p := 11) (by decide)
    (show Realizes fourCells121 (Multiplicative (ZMod 121)) from
      realizes_fillingOfAddCells _ _) (first := 1) (last := 12) (by decide)
  intro G _ e he
  have h₁ : e 1 ^ 1 = e 1 := pow_one _
  have h₂ : e 1 ^ 2 = e 2 := power_of_cell he (by decide) h₁ h₁
  have h₃ : e 1 ^ 3 = e 3 := power_of_cell he (by decide) h₂ h₁
  have h₆ : e 1 ^ 6 = e 6 := power_of_cell he (by decide) h₃ h₃
  change e 1 ^ (6 + 6) = e 12
  exact power_of_cell he (by decide) h₆ h₆

private def fiveCells289 : Filling 289 :=
  fillingOfAddCells {(1, 1, 2), (2, 2, 4), (4, 4, 8), (8, 1, 9), (9, 9, 18)} (by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide)

private theorem fiveCells289_identifies : Identifies fiveCells289 := by
  apply identifies_of_power_label (p := 17) (by decide)
    (show Realizes fiveCells289 (Multiplicative (ZMod 289)) from
      realizes_fillingOfAddCells _ _) (first := 1) (last := 18) (by decide)
  intro G _ e he
  have h₁ : e 1 ^ 1 = e 1 := pow_one _
  have h₂ : e 1 ^ 2 = e 2 := power_of_cell he (by decide) h₁ h₁
  have h₄ : e 1 ^ 4 = e 4 := power_of_cell he (by decide) h₂ h₂
  have h₈ : e 1 ^ 8 = e 8 := power_of_cell he (by decide) h₄ h₄
  have h₉ : e 1 ^ 9 = e 9 := power_of_cell he (by decide) h₈ h₁
  change e 1 ^ (9 + 9) = e 18
  exact power_of_cell he (by decide) h₉ h₉

/-- The minimum at order 49 is three. -/
theorem a_order49 : a 49 = 3 :=
  le_antisymm (Nat.sInf_le ⟨threeCells49, threeCells49_identifies, by decide⟩)
    (succ_le_a_prime_sq (p := 7) (k := 2) (by decide) (by decide) (by decide))

/-- The minimum at order 121 is four. -/
theorem a_order121 : a 121 = 4 :=
  le_antisymm (Nat.sInf_le ⟨fourCells121, fourCells121_identifies, by decide⟩)
    (succ_le_a_prime_sq (p := 11) (k := 3) (by decide) (by decide) (by decide))

/-- The minimum at order 289 is five. -/
theorem a_order289 : a 289 = 5 :=
  le_antisymm (Nat.sInf_le ⟨fiveCells289, fiveCells289_identifies, by decide⟩)
    (succ_le_a_prime_sq (p := 17) (k := 4) (by decide) (by decide) (by decide))

end ChernevCayley
