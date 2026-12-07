/- GID: D5/S3/Combinatorics/Partitions/ShlykConvexityIndex/Witness168
   generality: I
   mirror-B: none(waiver:scoped-index-witness)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The partition 3 + 5 + 24 + 41 + 42 + 53 of 168 has convexity index six. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.Partitions.ShlykConvexityIndex
import Mathlib.Tactic.FinCases

/-! The exact index-six witness for issue
https://github.com/the-omega-institute/trureturing/issues/36748.
It bounds the first total admitting index six from above. -/

open scoped BigOperators
open Finset

set_option autoImplicit false

namespace D5.S3.Combinatorics.Partitions.ShlykConvexityIndex.Witness168

open private embedVector embedVector_apply embedVector_off
  embedVector_restrict sum_embedVector IsPartition weight Index Representation
  Representation.mk Representation.coordinate Representation.positive Representation.normalized
  Representation.partition Representation.other Representation.zero_coordinate from
  D5.S3.Combinatorics.Partitions.ShlykConvexityIndex

private def part : Fin 6 ↪ Fin 168 where
  toFun := ![2, 4, 23, 40, 41, 52]
  inj' := by
    have h : ∀ i j : Fin 6, (![2, 4, 23, 40, 41, 52] : Fin 6 → Fin 168) i =
        ![2, 4, 23, 40, 41, 52] j → i = j := by decide
    exact fun {_ _} hij => h _ _ hij

private structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  deriving DecidableEq

private def Row.coords (z : Row) : Fin 6 → ℕ := ![z.a, z.b, z.c, z.d, z.e, z.f]

private def restrict (p : Fin 168 → ℕ) : Row :=
  ⟨p (part 0), p (part 1), p (part 2), p (part 3), p (part 4), p (part 5)⟩

private theorem restrict_coords (p : Fin 168 → ℕ) (i : Fin 6) :
    (restrict p).coords i = p (part i) := by
  fin_cases i <;> rfl

private noncomputable def lift (z : Row) : Fin 168 → ℕ := embedVector part z.coords

@[local simp] private theorem lift_coord (z : Row) (i : Fin 6) : lift z (part i) = z.coords i :=
  embedVector_apply part z.coords i

private theorem restrict_lift (z : Row) : restrict (lift z) = z := by
  cases z
  simp [restrict, Row.coords]

private theorem lift_restrict (p : Fin 168 → ℕ)
    (hp : ∀ j, j ∉ Set.range part → p j = 0) : lift (restrict p) = p := by
  unfold lift
  rw [funext (restrict_coords p)]
  exact embedVector_restrict part p hp

private def centerRow : Row := ⟨1, 1, 1, 1, 1, 1⟩

/-- The multiplicity vector of the partition with parts 3, 5, 24, 41, 42 and 53. -/
noncomputable def partition168 : Fin 168 → ℕ := lift centerRow

private def sizes : Row := ⟨3, 5, 24, 41, 42, 53⟩

private def dot (q z : Row) : ℕ :=
  q.a * z.a + q.b * z.b + q.c * z.c + q.d * z.d + q.e * z.e + q.f * z.f

private theorem dot_eq_sum (q z : Row) :
    dot q z = ∑ i : Fin 6, q.coords i * z.coords i := by
  simp [dot, Row.coords, Fin.sum_univ_succ, Nat.add_assoc]

private theorem lift_partition (z : Row) : IsPartition (lift z) ↔ dot sizes z = 168 := by
  unfold IsPartition weight lift
  rw [sum_embedVector, dot_eq_sum]
  have hsize (i : Fin 6) : (part i).val + 1 = sizes.coords i := by
    fin_cases i <;> rfl
  simp only [hsize]

private def forced : Fin 5 → Row :=
  ![⟨1, 0, 0, 3, 1, 0⟩, ⟨0, 0, 7, 0, 0, 0⟩, ⟨0, 4, 0, 0, 1, 2⟩,
    ⟨0, 0, 0, 0, 4, 0⟩, ⟨3, 0, 0, 0, 0, 3⟩]

private def forms : Fin 5 → Row :=
  ![⟨0, 7, 48, 88, 84, 112⟩, ⟨0, 5, 36, 60, 60, 80⟩, ⟨0, 11, 60, 105, 105, 140⟩,
    ⟨0, 3, 27, 46, 51, 63⟩, ⟨0, 2, 24, 42, 42, 59⟩]

private def sixth : Row := ⟨0, 4, 1, 2, 1, 0⟩

/- Each range spends only the mass left by the larger sizes. For the final
remainder, the count of fives is fixed modulo three. -/
private def rowsWithLargest (f : ℕ) : List Row :=
  let rf := 168 - 53 * f
  (List.range (rf / 42 + 1)).flatMap fun e =>
    let re := rf - 42 * e
    (List.range (re / 41 + 1)).flatMap fun d =>
      let rd := re - 41 * d
      (List.range (rd / 24 + 1)).flatMap fun c =>
        let rem := rd - 24 * c
        let residue := (2 * rem) % 3
        (List.range ((rem - 5 * residue) / 15 + 1)).filterMap fun k =>
          let b := residue + 3 * k
          if 5 * b ≤ rem then some ⟨(rem - 5 * b) / 3, b, c, d, e, f⟩ else none

private theorem row_mem_of_total (z : Row) (hz : dot sizes z = 168) :
    z ∈ rowsWithLargest z.f ∧ z.f < 4 := by
  obtain ⟨a, b, c, d, e, f⟩ := z
  change 3 * a + 5 * b + 24 * c + 41 * d + 42 * e + 53 * f = 168 at hz
  change (⟨a, b, c, d, e, f⟩ : Row) ∈ rowsWithLargest f ∧ f < 4
  refine ⟨?_, by omega⟩
  unfold rowsWithLargest
  refine List.mem_flatMap.mpr ⟨e, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨d, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨c, List.mem_range.mpr (by omega), ?_⟩
  let rem := 168 - 53 * f - 42 * e - 41 * d - 24 * c
  have hrem : rem = 3 * a + 5 * b := by dsimp [rem]; omega
  have hb : (2 * rem) % 3 + 3 * (b / 3) = b := by omega
  apply List.mem_filterMap.mpr
  refine ⟨b / 3, List.mem_range.mpr ?_, ?_⟩
  · change b / 3 < (rem - 5 * ((2 * rem) % 3)) / 15 + 1
    omega
  · change (if 5 * ((2 * rem) % 3 + 3 * (b / 3)) ≤ rem then
      some (⟨(rem - 5 * ((2 * rem) % 3 + 3 * (b / 3))) / 3,
        (2 * rem) % 3 + 3 * (b / 3), c, d, e, f⟩ : Row) else none) = some _
    rw [hb, ite_eq_left (show 5 * b ≤ rem by omega)]
    congr 2
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
-- This checks five forms over four bounded enumerations in the kernel.
private theorem separator_checks (i : Fin 5) (f : Fin 4) :
    (rowsWithLargest f.val).all
      (fun z => decide (dot (forms i) z < dot (forms i) centerRow ∨
        z = centerRow ∨ z = forced i)) = true := by
  fin_cases i <;> fin_cases f <;> decide +kernel

private theorem forced_above_center (i : Fin 5) :
    dot (forms i) centerRow < dot (forms i) (forced i) := by
  fin_cases i <;> decide

private theorem separator (i : Fin 5) (z : Row) (hz : dot sizes z = 168) :
    dot (forms i) centerRow ≤ dot (forms i) z ↔ z = centerRow ∨ z = forced i := by
  obtain ⟨hmem, hf⟩ := row_mem_of_total z hz
  constructor
  · intro h
    have hc := of_decide_eq_true (List.all_eq_true.mp (separator_checks i ⟨z.f, hf⟩) z hmem)
    exact hc.resolve_left (not_lt_of_ge h)
  · rintro (rfl | rfl)
    · exact le_rfl
    · exact (forced_above_center i).le

private theorem dot_average {r : ℕ} {p : Fin r → Fin 168 → ℕ} {μ : Fin r → ℝ}
    (h : Representation partition168 p μ) (q : Row) :
    (dot q centerRow : ℝ) = ∑ j, μ j * (dot q (restrict (p j)) : ℝ) := by
  have hcoord (i : Fin 6) := Representation.coordinate h (part i)
  simp only [partition168, lift_coord] at hcoord
  simp only [dot_eq_sum, Nat.cast_sum, Nat.cast_mul, restrict_coords, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hcoord, Finset.mul_sum, mul_left_comm]

private theorem forced_occurs {r : ℕ} {p : Fin r → Fin 168 → ℕ} {μ : Fin r → ℝ}
    (h : Representation partition168 p μ)
    (ht : ∀ j, dot sizes (restrict (p j)) = 168)
    (ho : ∀ j, restrict (p j) ≠ centerRow) (i : Fin 5) :
    ∃ j, restrict (p j) = forced i := by
  by_contra! hn
  have hle (j : Fin r) : (dot (forms i) (restrict (p j)) : ℝ) ≤
      (dot (forms i) centerRow : ℝ) - 1 := by
    have hj := lt_of_not_ge (fun hge => ((separator i _ (ht j)).mp hge).elim (ho j) (hn j))
    have hstep : dot (forms i) (restrict (p j)) + 1 ≤ dot (forms i) centerRow := hj
    exact le_sub_iff_add_le.mpr (by exact_mod_cast hstep)
  have havg := dot_average h (forms i)
  have hbound : (∑ j, μ j * (dot (forms i) (restrict (p j)) : ℝ)) ≤
      ∑ j, μ j * ((dot (forms i) centerRow : ℝ) - 1) :=
    Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (hle j) (Representation.positive h j).le)
  rw [← havg, ← Finset.sum_mul, Representation.normalized h, one_mul] at hbound
  linarith

private def leftForm : Row := ⟨6, 3, 0, 0, 0, 0⟩
private def rightForm : Row := ⟨0, 0, 0, 2, 0, 6⟩

private theorem extra_occurs {r : ℕ} {p : Fin r → Fin 168 → ℕ} {μ : Fin r → ℝ}
    (h : Representation partition168 p μ) :
    ∃ j, ∀ i, restrict (p j) ≠ forced i := by
  by_contra! hn
  have hforced (i : Fin 5) : dot leftForm (forced i) = dot rightForm (forced i) := by
    fin_cases i <;> decide
  have heq (j : Fin r) : dot leftForm (restrict (p j)) = dot rightForm (restrict (p j)) := by
    obtain ⟨i, hi⟩ := hn j
    simpa only [hi] using hforced i
  have hleft := dot_average h leftForm
  have hright := dot_average h rightForm
  simp only [heq] at hleft
  have hc : dot leftForm centerRow ≠ dot rightForm centerRow := by decide
  apply hc
  exact_mod_cast hleft.trans hright.symm

private theorem minimum_terms {r : ℕ} {p : Fin r → Fin 168 → ℕ} {μ : Fin r → ℝ}
    (h : Representation partition168 p μ) : 6 ≤ r := by
  classical
  have hr (j : Fin r) : lift (restrict (p j)) = p j :=
    lift_restrict _ (fun s hs =>
      Representation.zero_coordinate h (embedVector_off part centerRow.coords s hs) j)
  have ht (j : Fin r) : dot sizes (restrict (p j)) = 168 :=
    (lift_partition _).mp (by rw [hr j]; exact Representation.partition h j)
  have ho (j : Fin r) : restrict (p j) ≠ centerRow := by
    intro hj
    apply Representation.other h j
    rw [← hr j, hj]
    rfl
  choose index hi using forced_occurs h ht ho
  obtain ⟨extra, hextra⟩ := extra_occurs h
  have hforced : ∀ i j, forced i = forced j → i = j := by decide
  let select : Option (Fin 5) → Fin r
    | none => extra
    | some i => index i
  have hinj : Function.Injective select := by
    rintro (_ | i) (_ | j) hij
    · rfl
    · exact (hextra j (by rw [← hi j]; exact congrArg (restrict ∘ p) hij)).elim
    · exact (hextra i (by rw [← hi i]; exact congrArg (restrict ∘ p) hij.symm)).elim
    · congr 1
      exact hforced i j (by rw [← hi i, ← hi j]; exact congrArg (restrict ∘ p) hij)
  simpa using Fintype.card_le_of_injective select hinj

private def witness : Fin 6 → Row := Fin.snoc forced sixth

private noncomputable def weights : Fin 6 → ℝ := ![1 / 4, 1 / 8, 1 / 8, 1 / 8, 1 / 4, 1 / 8]

private theorem witness_representation : Representation partition168 (lift ∘ witness) weights := by
  have hdiff : ∀ i j, witness i = witness j → i = j := by decide
  have hother : ∀ j, witness j ≠ centerRow := by decide
  refine Representation.mk ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j hij
    exact hdiff i j (by simpa only [Function.comp_apply, restrict_lift] using congrArg restrict hij)
  · intro j hj
    exact hother j (by simpa only [Function.comp_apply, partition168, restrict_lift] using
      (congrArg restrict hj))
  · intro j
    apply (lift_partition _).mpr
    fin_cases j <;> decide
  · intro j
    fin_cases j <;> norm_num [weights]
  · norm_num [weights, Fin.sum_univ_succ]
  · intro s
    by_cases hs : s ∈ Set.range part
    · obtain ⟨i, rfl⟩ := hs
      simp only [partition168, Function.comp_apply, lift_coord]
      have hentries : witness = ![forced 0, forced 1, forced 2, forced 3, forced 4, sixth] := by
        funext j
        fin_cases j <;> rfl
      rw [hentries]
      fin_cases i <;> norm_num [centerRow, forced, sixth, Row.coords, Fin.sum_univ_succ, weights]
    · simp [partition168, Function.comp_apply, lift, embedVector_off _ _ _ hs]

/-- The partition of 168 with one copy of each of the six given parts has index six. -/
theorem partition168_has_convexity_index_six :
    (∑ s : Fin 168, (s.val + 1) * partition168 s) = 168 ∧
    (∃ (y : Fin 6 → Fin 168 → ℕ) (μ : Fin 6 → ℝ),
      Function.Injective y ∧ (∀ j, y j ≠ partition168) ∧
      (∀ j, (∑ s, (s.val + 1) * y j s) = 168) ∧
      (∀ j, 0 < μ j) ∧ (∑ j, μ j) = 1 ∧
      (∀ s, (partition168 s : ℝ) = ∑ j, μ j * (y j s : ℝ))) ∧
    ∀ (r : ℕ) (y : Fin r → Fin 168 → ℕ) (μ : Fin r → ℝ),
      Function.Injective y → (∀ j, y j ≠ partition168) →
      (∀ j, (∑ s, (s.val + 1) * y j s) = 168) →
      (∀ j, 0 < μ j) → (∑ j, μ j) = 1 →
      (∀ s, (partition168 s : ℝ) = ∑ j, μ j * (y j s : ℝ)) → 6 ≤ r := by
  have hindex : Index 6 partition168 :=
    ⟨⟨lift ∘ witness, weights, witness_representation⟩, fun _ _ _ h => minimum_terms h⟩
  obtain ⟨⟨y, μ, ⟨hd, ho, hp, hpos, hn, hc⟩⟩, hmin⟩ := hindex
  refine ⟨(lift_partition centerRow).mpr (by decide), ⟨y, μ, hd, ho, hp, hpos, hn, hc⟩, ?_⟩
  intro r z ν h₁ h₂ h₃ h₄ h₅ h₆
  exact hmin r z ν (Representation.mk h₁ h₂ h₃ h₄ h₅ h₆)

end D5.S3.Combinatorics.Partitions.ShlykConvexityIndex.Witness168
