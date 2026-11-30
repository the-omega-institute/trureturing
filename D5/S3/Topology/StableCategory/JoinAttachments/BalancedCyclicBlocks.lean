/- GID: D5/S3/Topology/StableCategory/JoinAttachments/BalancedCyclicBlocks
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/BalancedCyclicBlocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Balanced cyclic blocks place each short window across two or three block boundaries. -/

import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Max

/-! Arithmetic of consecutive balanced block boundaries. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.JoinAttachments.BalancedCyclicBlocks

/-- The lifted boundary of a block in the balanced partition. -/
def start (n k b : ℕ) : ℕ := b * n / k

/-- A fixed number of blocks has either the lower or upper balanced length. -/
theorem sum_bounds {n k : ℕ} (hk : 0 < k) (b j : ℕ) :
    j * n / k ≤ start n k (b + j) - start n k b ∧
    start n k (b + j) - start n k b ≤ (j * n + (k - 1)) / k := by
  have hzero : (k - 1) / k = 0 := Nat.div_eq_of_lt (by omega)
  have hrem : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
  have hceil : (j * n + (k - 1)) / k =
      j * n / k + (if k ≤ j * n % k + (k - 1) then 1 else 0) := by
    rw [Nat.add_div hk, hzero, hrem, Nat.add_zero]
  have hstart : start n k (b + j) - start n k b =
      j * n / k + (if k ≤ b * n % k + j * n % k then 1 else 0) := by
    unfold start
    rw [Nat.add_mul, Nat.add_div hk, Nat.add_assoc, Nat.add_sub_cancel_left]
  by_cases h : k ≤ b * n % k + j * n % k
  · have hb := Nat.mod_lt (b * n) hk
    have hc : k ≤ j * n % k + (k - 1) := by omega
    have hh : start n k (b + j) - start n k b = j * n / k + 1 := by
      simpa only [ite_eq_left h] using hstart
    have he : (j * n + (k - 1)) / k = j * n / k + 1 := by
      simpa only [ite_eq_left hc] using hceil
    rw [hh, he]
    exact ⟨Nat.le_succ _, le_rfl⟩
  · have hh : start n k (b + j) - start n k b = j * n / k := by
      simpa only [ite_eq_right h, Nat.add_zero] using hstart
    rw [hh]
    exact ⟨le_rfl, Nat.div_le_div_right (Nat.le_add_right _ _)⟩

/-- After one circuit the lifted block boundaries translate by the size of the cycle. -/
theorem start_period {n k : ℕ} (hk : 0 < k) (b : ℕ) :
    start n k (b + k) = start n k b + n := by
  unfold start
  rw [Nat.add_mul, Nat.add_mul_div_left _ _ hk]

private theorem quotient_window {p q k : ℕ} (hk : 0 < k) (h : p ≤ q * k) :
    (p + (k - 1)) / k ≤ q := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hk).mpr
  rw [Nat.succ_mul]
  omega

/-- Every sufficiently large dimension has an even number of blocks in the
balanced range. The weaker separate lower bound on block size also
permits the four-dimensional family with at least twelve vertices. -/
theorem even_block_count {D n : ℕ} (hD : 5 ≤ D) (hn : 2 * D < n)
    (hsize : 12 ≤ n) :
    ∃ k : ℕ, Even k ∧ 6 ≤ k ∧ 2 * k ≤ n ∧ 2 * n ≤ D * k ∧ D * k ≤ 3 * n := by
  let m := (n + (D - 1)) / D
  have hpos : 0 < D := by omega
  have hrem : (n + (D - 1)) % D < D := Nat.mod_lt _ hpos
  have hdiv : (n + (D - 1)) % D + D * m = n + (D - 1) := Nat.mod_add_div _ _
  have hm : 3 ≤ m := by
    apply (Nat.le_div_iff_mul_le hpos).mpr
    omega
  have hnD : n ≤ D * m ∧ D * m ≤ n + D - 1 := by omega
  by_cases hd : D = 5 ∧ n < 20
  · obtain ⟨rfl, hn20⟩ := hd
    by_cases hn16 : n < 16
    · exact ⟨6, ⟨3, rfl⟩, by omega, by omega, by omega, by omega⟩
    · exact ⟨8, ⟨4, rfl⟩, by omega, by omega, by omega, by omega⟩
  · refine ⟨m + m, ⟨m, rfl⟩, by omega, ?_, ?_, ?_⟩
    · have h4 : 4 * m ≤ n := by
        rcases eq_or_lt_of_le hD with rfl | hgt
        · have hn20 : 20 ≤ n := by omega
          simp [m]
          omega
        · -- The least m is three. Hence (D−4)m ≥ D−1.
          have hprod : (D - 4) * 3 ≤ (D - 4) * m := Nat.mul_le_mul_left _ hm
          have he : (D - 4) * m + 4 * m = D * m := by
            rw [← Nat.add_mul, show D - 4 + 4 = D by omega]
          omega
      omega
    · rw [Nat.mul_add]
      omega
    · rw [Nat.mul_add]
      omega

/-- In the balanced range every block has at least two vertices, any
consecutive pair has at most `D` vertices, and any triple has at least
`D`. These are the bounds needed for the old complement cuts. -/
theorem balanced_lengths {D n k : ℕ} (hk : 0 < k) (hD : 5 ≤ D)
    (hsize : 2 * k ≤ n) (hpair : 2 * n ≤ D * k) (htriple : D * k ≤ 3 * n)
    (b : ℕ) :
    2 ≤ start n k (b + 1) - start n k b ∧
    start n k (b + 1) - start n k b ≤ D - 2 ∧
    start n k (b + 2) - start n k b ≤ D ∧
    D ≤ start n k (b + 3) - start n k b := by
  have h1 := sum_bounds (n := n) hk b 1
  have h2 := sum_bounds (n := n) hk b 2
  have h3 := sum_bounds (n := n) hk b 3
  simp only [Nat.one_mul] at h1
  have hupper : n ≤ (D - 2) * k := by
    have hsplit : D * k = (D - 2) * k + (D - 2) * k - (D - 4) * k := by
      have he : (D - 2) * k + (D - 2) * k = D * k + (D - 4) * k := by
        rw [← Nat.add_mul, ← Nat.add_mul]
        congr 1
        omega
      omega
    omega
  exact ⟨((Nat.le_div_iff_mul_le hk).mpr hsize).trans h1.1,
    h1.2.trans (quotient_window hk hupper), h2.2.trans (quotient_window hk hpair),
    ((Nat.le_div_iff_mul_le hk).mpr htriple).trans h3.1⟩

private theorem index_le_start {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (b : ℕ) :
    b ≤ start n k b :=
  (Nat.le_div_iff_mul_le hk).mpr (Nat.mul_le_mul_left b hkn)

private theorem starts_strict {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    StrictMono (start n k) := by
  apply strictMono_nat_of_lt_succ
  intro b
  have h := (sum_bounds (n := n) hk b 1).1
  have hz : 1 ≤ 1 * n / k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hkn)
  omega

/-- Every lifted vertex has one block index, including across the seam. -/
theorem existsUnique_block {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (x : ℕ) :
    ∃! b : ℕ, start n k b ≤ x ∧ x < start n k (b + 1) := by
  let candidates := (Finset.range (x + 1)).filter fun b => start n k b ≤ x
  have hn : candidates.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    simp [start]
  let b := candidates.max' hn
  have hb : b ∈ candidates := Finset.max'_mem _ _
  have hleft := (Finset.mem_filter.mp hb).2
  have hright : x < start n k (b + 1) := by
    by_contra! h
    have hidx := (index_le_start hk hkn (b + 1)).trans h
    have hmem : b + 1 ∈ candidates := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), h⟩
    have := Finset.le_max' candidates (b + 1) hmem
    change b + 1 ≤ b at this
    omega
  refine ⟨b, ⟨hleft, hright⟩, ?_⟩
  intro c hc
  rcases lt_trichotomy b c with h | h | h
  · have hbounds := (starts_strict hk hkn).monotone (show b + 1 ≤ c by omega)
    omega
  · exact h.symm
  · have hbounds := (starts_strict hk hkn).monotone (show c + 1 ≤ b by omega)
    omega


run_cmd do
  for decl in [``start, ``sum_bounds, ``start_period, ``even_block_count, ``balanced_lengths, ``existsUnique_block] do
    let axioms ← Lean.collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axioms for {decl}: {axioms}"

end D5.S3.Topology.StableCategory.JoinAttachments.BalancedCyclicBlocks
