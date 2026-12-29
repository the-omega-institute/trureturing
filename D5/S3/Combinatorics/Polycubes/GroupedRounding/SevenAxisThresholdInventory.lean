/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisThresholdInventory
   generality: I
   mirror-B: none(waiver:covered-by-seven-axis-cutoff-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The packed inventory covers every sorted seven-axis natural threshold family. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.FiveAxisFirstOddComparison
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCertificateCore

/-! The packed inventory covers every sorted seven-axis natural threshold family. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails

namespace SevenInventoryCoverage
open Finset
open D5.S3.Combinatorics.Polycubes.GroupedRounding.FiveAxisFirstOddComparison.PrefixSearch

def decode (mask : ℕ) : Finset (Fin 7) :=
  univ.filter fun i => mask.testBit i.val

def prefixCount (mask stop : ℕ) : ℕ :=
  ((List.range stop).filter mask.testBit).length

def bit (mask i : ℕ) : ℤ :=
  if mask.testBit i then 1 else 0

theorem prefix_exact : ∀ (mask : Fin 128) (stop : Fin 8),
    (∑ i ∈ range stop.val, bit mask.val i) = (prefixCount mask.val stop.val : ℤ) := by
  decide +kernel

def extended (w : Fin 7 → ℕ) (i : ℕ) : ℤ :=
  if hi : i < 7 then w ⟨i, hi⟩ else 0

theorem score_exact (w : Fin 7 → ℕ) (a : ℕ) :
    (∑ i ∈ range 7, extended w i * bit a i) = (∑ j ∈ decode a, w j : ℕ) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => extended w i * bit a i) 7]
  simp only [decode, sum_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : a.testBit i.val = true <;> simp [extended, bit, i.isLt, h]

theorem wins_monotone (w : Fin 7 → ℕ) (ordered : Antitone w) (a b : Fin 128)
    (prefixLe : ∀ j : Fin 8, prefixCount a.val j.val ≤ prefixCount b.val j.val) :
    (∑ i ∈ decode a.val, w i) ≤ ∑ i ∈ decode b.val, w i := by
  have allPrefix (j : Fin 8) :
      ∑ i ∈ range j.val, bit a.val i ≤ ∑ i ∈ range j.val, bit b.val i := by
    simpa only [prefix_exact, Int.ofNat_le] using
      (show ((prefixCount a.val j.val : ℕ) : ℤ) ≤ (prefixCount b.val j.val : ℕ) by
        exact_mod_cast prefixLe j)
  have compare := weighted_sum_le_of_prefix_dominance 7 (extended w) (bit a.val) (bit b.val)
    (by intro i hi; simp [extended, hi]) (fun i hi => by
      have h₁ : i < 7 := by omega
      have h₂ : i + 1 < 7 := by omega
      simpa only [extended, dite_eq_left h₁, dite_eq_left h₂, Int.ofNat_le] using
        ordered (show (⟨i, h₁⟩ : Fin 7) ≤ ⟨i + 1, h₂⟩ by exact Nat.le_succ i))
    (fun k hk => allPrefix ⟨k, by omega⟩)
  simpa only [score_exact, Int.ofNat_le] using compare

def encode (set : Finset (Fin 7)) : ℕ := ∑ i ∈ set, 2 ^ i.val

theorem encode_bound : ∀ set : Finset (Fin 7), encode set < 128 := by decide +kernel
theorem decode_encode : ∀ set : Finset (Fin 7), decode (encode set) = set := by decide +kernel
theorem encode_decode : ∀ mask : Fin 128, encode (decode mask.val) = mask.val := by decide +kernel

def erased (a : ℕ) (g : Fin 7) : ℕ := a ^^^ (1 <<< g.val)

theorem erased_bound : ∀ (a : Fin 128) (g : Fin 7), erased a.val g < 128 := by decide +kernel
theorem decode_erased : ∀ (a : Fin 128) (g : Fin 7), a.val.testBit g.val = true →
    decode (erased a.val g) = (decode a.val).erase g := by decide +kernel

def dominance (a b : Nat) : Bool :=
  (List.range 8).all fun i => decide (prefixCount a i ≤ prefixCount b i)

theorem checkedTable (a b : Fin 128) :
    (upperMasks[a.val]!).testBit b.val = dominance a.val b.val ∧
    (lowerMasks[a.val]!).testBit b.val = dominance b.val a.val := by
  revert a b
  decide +kernel

theorem dominance_self (a : Nat) : dominance a a = true := by
  simp [dominance]

theorem test_full (a : Fin 128) : fullMask.testBit a.val = true := by
  exact (Nat.testBit_two_pow_sub_one 128 a.val).trans (decide_eq_true a.isLt)

theorem filter_pivot (pending excluded : Nat) (existsBit : pending ≠ 0)
    (p : Fin 128) (pivot : pending.log2 = p.val) (removed : excluded.testBit p.val = true) :
    pending &&& (fullMask ^^^ excluded) < 2 ^ p.val := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rcases eq_or_lt_of_le hi with eq | lt
  · subst i
    simp only [Nat.testBit_and, Nat.testBit_xor, test_full p, removed]
    cases pending.testBit p.val <;> decide
  · have z : pending.testBit i = false := Nat.testBit_lt_two_pow
      ((Nat.log2_lt existsBit).mp (pivot.symm ▸ lt))
    simp [z]

theorem packed_covers (wins : Fin 128 → Bool)
    (closed : ∀ a b, dominance a.val b.val = true → wins a = true → wins b = true)
    (fuel : Nat) (branch : PackedBranch)
    (boundedFuel : branch.pending < 2 ^ fuel) (bounded : branch.pending < 2 ^ 128)
    (fixed : ∀ a : Fin 128,
      branch.included.testBit a.val = if branch.pending.testBit a.val then false else wins a) :
    ∃ answer ∈ packedEnumerate fuel branch, ∀ a : Fin 128, answer.testBit a.val = wins a := by
  induction fuel generalizing branch with
  | zero =>
    have empty : branch.pending = 0 := by simpa using boundedFuel
    exact ⟨branch.included, by simp [packedEnumerate, empty],
      fun a => by simpa [empty] using fixed a⟩
  | succ fuel ih =>
    by_cases empty : branch.pending = 0
    · exact ⟨branch.included, by simp [packedEnumerate, empty],
        fun a => by simpa [empty] using fixed a⟩
    let p : Fin 128 := ⟨branch.pending.log2, (Nat.log2_lt empty).mpr bounded⟩
    have pSmall : p.val ≤ fuel := Nat.lt_succ_iff.mp ((Nat.log2_lt empty).mpr boundedFuel)
    have limits (x : Nat) (small : x < 2 ^ p.val) : x < 2 ^ fuel ∧ x < 2 ^ 128 :=
      ⟨small.trans_le (Nat.pow_le_pow_right (by decide) pSmall),
       small.trans_le (Nat.pow_le_pow_right (by decide) p.isLt.le)⟩
    have bigStep : packedEnumerate (fuel+1) branch =
        packedEnumerate fuel (winningBranch branch p.val) ++
        packedEnumerate fuel (losingBranch branch p.val) := by
      simp [packedEnumerate, empty, p]
    have upperSelf : (upperMasks[p.val]!).testBit p.val = true :=
      (checkedTable p p).1.trans (dominance_self p.val)
    have lowerSelf : (lowerMasks[p.val]!).testBit p.val = true :=
      (checkedTable p p).2.trans (dominance_self p.val)
    by_cases win : wins p = true
    · let next := winningBranch branch p.val
      have h := limits _ (filter_pivot branch.pending _ empty p rfl upperSelf)
      have remain (a : Fin 128) :
          next.included.testBit a.val = if next.pending.testBit a.val then false else wins a := by
        have was := fixed a
        simp only [next, winningBranch, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor,
          test_full a, (checkedTable p a).1]
        rw [was]
        cases branch.pending.testBit a.val <;> simp
        exact fun related => closed p a related win
      obtain ⟨answer, member, exactBits⟩ := ih next h.1 h.2 remain
      exact ⟨answer, by rw [bigStep]; exact List.mem_append_left _ member, exactBits⟩
    · let next := losingBranch branch p.val
      have h := limits _ (filter_pivot branch.pending _ empty p rfl lowerSelf)
      have remain (a : Fin 128) :
          next.included.testBit a.val = if next.pending.testBit a.val then false else wins a := by
        simp only [next, losingBranch, Nat.testBit_and, Nat.testBit_xor,
          test_full a, (checkedTable p a).2]
        rw [fixed a]
        cases branch.pending.testBit a.val <;> simp
        intro related
        · cases ha : wins a
          · rfl
          · exact (win (closed a p related ha)).elim
      obtain ⟨answer, member, exactBits⟩ := ih next h.1 h.2 remain
      exact ⟨answer, by rw [bigStep]; exact List.mem_append_right _ member, exactBits⟩

theorem full_coverage (wins : Fin 128 → Bool)
    (closed : ∀ a b, dominance a.val b.val = true → wins a = true → wins b = true) :
    ∃ answer ∈ packedEnumerate 128 ⟨fullMask, 0⟩,
      ∀ a : Fin 128, answer.testBit a.val = wins a :=
  packed_covers wins closed 128 _ (by decide) (by decide) (by simp [test_full])

theorem column_exact : ∀ (g : Fin 7) (a : Fin 128),
    (columnMasks[g.val]!).testBit a.val = a.val.testBit g.val := by
  decide +kernel

theorem predecessor_shift : ∀ (g : Fin 7) (a : Fin 128),
    (decide ((1 <<< g.val) ≤ a.val) &&
      !(a.val - (1 <<< g.val)).testBit g.val) = a.val.testBit g.val ∧
    (a.val.testBit g.val = true →
      a.val - (1 <<< g.val) = a.val ^^^ (1 <<< g.val)) := by
  decide +kernel


theorem full_shift (g : Fin 7) (a : Fin 128) (family : Nat) :
    (((family &&& (fullMask ^^^ columnMasks[g.val]!)) <<< (1 <<< g.val)).testBit a.val) =
      (a.val.testBit g.val && family.testBit (a.val ^^^ (1 <<< g.val))) := by
  rw [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_xor]
  have bound : a.val - (1 <<< g.val) < 128 := lt_of_le_of_lt (Nat.sub_le ..) a.isLt
  rw [test_full ⟨_, bound⟩, column_exact g ⟨_, bound⟩]
  simp only [Bool.true_xor, Bool.and_left_comm (decide _), predecessor_shift]
  cases h : a.val.testBit g.val
  · simp
  · rw [(predecessor_shift g a).2 h]; simp

theorem fold_has_bit (xs : List Nat) (f : Nat → Nat) (acc a : Nat) :
    (xs.foldl (fun data g => data ||| f g) acc).testBit a =
      (acc.testBit a || xs.any (fun g => (f g).testBit a)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons g tail ih => simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

theorem test_minimal (family : Nat) (a : Fin 128) :
    (minimalPacked family).testBit a.val =
      (family.testBit a.val &&
        (List.finRange 7).all (fun g =>
          !a.val.testBit g.val || !family.testBit (a.val ^^^ (1 <<< g.val)))) := by
  unfold minimalPacked
  simp only [Nat.testBit_and, Nat.testBit_xor, test_full a, Bool.true_xor,
    fold_has_bit, Nat.zero_testBit, Bool.false_or, List.not_any_eq_all_not]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, List.all_eq_true]
  constructor
  · intro checked g _
    have h := checked g.val (List.mem_range.mpr g.isLt)
    rw [full_shift g a family, Bool.not_and] at h
    exact h
  · intro checked g inside
    let i : Fin 7 := ⟨g, List.mem_range.mp inside⟩
    rw [full_shift i a family, Bool.not_and]
    exact checked i (by simp)

theorem unpack_contains (fuel rows : Nat) (bound : rows < 2 ^ fuel) (a : Nat) :
    a ∈ unpackRows fuel rows ↔ rows.testBit a = true := by
  induction fuel generalizing rows with
  | zero =>
    have h : rows = 0 := by simpa using bound
    simp [h, unpackRows]
  | succ n ih =>
    by_cases empty : rows = 0
    · simp [empty, unpackRows]
    have high := Nat.testBit_log2 empty
    have small : rows ^^^ (1 <<< rows.log2) < 2 ^ n := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      by_cases eq : rows.log2 = i
      · simp [← eq, high]
      · have lt : rows.log2 < i :=
          lt_of_le_of_ne ((Nat.lt_succ_iff.mp ((Nat.log2_lt empty).mpr bound)).trans hi) eq
        have zeroBit := Nat.testBit_lt_two_pow ((Nat.log2_lt empty).mp lt)
        simp [zeroBit, eq]
    simp only [unpackRows, beq_iff_eq, ite_eq_right empty, List.mem_cons, ih _ small]
    rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases eq : a = rows.log2
    · simp [eq, high]
    · simp [eq, Ne.symm eq]


theorem row_list_bounded (packed : Nat) (bound : packed < 2^128) :
    ∀ a ∈ unpackRows 128 packed, a < 128 := by
  intro a present
  have on := (unpack_contains _ _ bound _).mp present
  by_contra gt
  exact (not_le_of_gt bound) ((Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt (by exact gt))).trans
    (Nat.ge_two_pow_of_testBit on))

theorem bound_minimal (family : Nat) (bound : family < 2^128) :
    minimalPacked family < 2^128 := Nat.and_le_left.trans_lt bound

theorem exact_sorted_inventory (M : Finset (Finset (Fin 7))) (w : Fin 7 → Nat) (q : Nat)
    (anti : IsAntichain (· ⊆ ·) (M : Set (Finset (Fin 7)))) (ordered : Antitone w)
    (correct : ∀ S, (∃ U ∈ M, U ⊆ S) ↔ q ≤ ∑ i ∈ S, w i)
    (valid : ∀ family ∈ packedEnumerate 128 ⟨fullMask, 0⟩, family < 2^128) :
    ∃ family ∈ packedEnumerate 128 ⟨fullMask, 0⟩,
      M = ((unpackRows 128 (minimalPacked family)).map decode).toFinset := by
  let wins (a : Fin 128) : Bool := decide (q ≤ ∑ i ∈ decode a.val, w i)
  have monotone (a b : Fin 128) (rel : dominance a.val b.val = true) (win : wins a = true) : wins b = true := by
    have prefixes (j : Fin 8) : prefixCount a.val j.val ≤ prefixCount b.val j.val :=
      of_decide_eq_true (List.all_eq_true.mp rel j.val (List.mem_range.mpr j.isLt))
    exact decide_eq_true ((of_decide_eq_true win : q ≤ ∑ i ∈ decode a.val, w i).trans
      (wins_monotone w ordered a b prefixes))
  obtain ⟨family, member, exactBits⟩ := full_coverage wins monotone
  let packed := minimalPacked family
  have limited := bound_minimal family (valid family member)
  have test (a : Fin 128) : family.testBit a.val = true ↔ ∃ U ∈ M, U ⊆ decode a.val := by
    rw [exactBits, show wins a = true ↔ q ≤ ∑ i ∈ decode a.val, w i by simp [wins]]
    exact (correct _).symm
  have remove_wins (a : Fin 128) (g : Fin 7) (inside : g ∈ decode a.val) :
      family.testBit (erased a.val g) = true ↔ ∃ U ∈ M, U ⊆ (decode a.val).erase g := by
    have on : a.val.testBit g.val = true := (mem_filter.mp inside).2
    let b : Fin 128 := ⟨erased a.val g, erased_bound a g⟩
    have same : decode b.val = (decode a.val).erase g := decode_erased a g on
    simpa only [b, same] using test b
  have minimal (a : Fin 128) : packed.testBit a.val = true ↔ decode a.val ∈ M := by
    rw [show packed = minimalPacked family from rfl, test_minimal, Bool.and_eq_true_iff, test a, List.all_eq_true]
    constructor
    · rintro ⟨⟨U, hU, subset⟩, minimal⟩
      by_cases eq : U = decode a.val
      · exact eq ▸ hU
      · have lacks : ∃ g ∈ decode a.val, g ∉ U := by
          by_contra! nonexistent
          exact eq (Subset.antisymm subset nonexistent)
        obtain ⟨g, inside, outside⟩ := lacks
        have off : family.testBit (erased a.val g) = false := by
          have h := minimal g (by simp)
          have on : a.val.testBit g.val = true := (mem_filter.mp inside).2
          simpa [on, erased] using h
        have yes := (remove_wins a g inside).mpr ⟨U, hU, fun x hx =>
          mem_erase.mpr ⟨fun eq => outside (eq ▸ hx), subset hx⟩⟩
        simp [off] at yes
    · intro row
      refine ⟨⟨decode a.val, row, Subset.rfl⟩, ?_⟩
      intro g _
      by_cases on : a.val.testBit g.val = true
      · have inside : g ∈ decode a.val := mem_filter.mpr ⟨mem_univ g, on⟩
        have no : family.testBit (erased a.val g) ≠ true := by
          intro hit
          obtain ⟨U, hU, sub⟩ := (remove_wins a g inside).mp hit
          have ne : U ≠ decode a.val := fun eq => notMem_erase g _ (sub (eq.symm ▸ inside))
          exact anti hU row ne (sub.trans (erase_subset _ _))
        have off : family.testBit (erased a.val g) = false := Bool.eq_false_iff.mpr no
        simp only [on, Bool.not_true, Bool.false_or]
        change (!family.testBit (erased a.val g)) = true
        simp [off]
      · cases h : a.val.testBit g.val <;> simp_all
  refine ⟨family, member, ?_⟩
  ext row
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · intro h
    let a : Fin 128 := ⟨encode row, encode_bound row⟩
    have eq : decode a.val = row := decode_encode row
    exact ⟨a.val, (unpack_contains _ _ limited _).mpr ((minimal a).mpr (eq ▸ h)), eq⟩
  · rintro ⟨a, ha, rfl⟩
    let b : Fin 128 := ⟨a, row_list_bounded packed limited a ha⟩
    exact (minimal b).mp ((unpack_contains _ _ limited _).mp ha)

end SevenInventoryCoverage
end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails
