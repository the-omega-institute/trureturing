/- GID: D5/S3/Arith/Additive/NathansonAdditiveHBasisWeakRefutation
   generality: I
   mirror-B: D5/B/S3/Arith/Additive/NathansonAdditiveHBasisWeakRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Arith/Additive/NathansonAdditiveHBasisWeakRefutation.claim; result=D5/S3/Arith/Additive/NathansonAdditiveHBasisWeakRefutation.result; claim=D5/S3/Arith/Additive/NathansonAdditiveHBasisWeakRefutation.claim
   digest: Refutes Nathanson Problem 12(1) by comparing endpoints 99 and 89 at h=8 and k=4. -/

import D5.S3.Arith.NathansonAdditiveHBasisRefutation

open scoped Pointwise

namespace D5.S3.Arith.Additive.NathansonAdditiveHBasisWeakRefutation

open NathansonAdditiveHBasisRefutation (segmentLength nonnegativeMaximum)

/-- Problem 12(1) of arXiv:2605.26425v3, on the domain where `ell_h(A)` is defined. -/
def claim : Prop :=
  ∀ h k : ℕ, 2 ≤ h → 2 ≤ k → ∀ A : Finset ℤ, A.card = k →
    (∃ a ∈ A, a < 0) → (0 : ℤ) ∈ h • A →
      segmentLength h A ≤ nonnegativeMaximum h k

private def firstGap (b : ℕ) : ℕ :=
  9 + (b - 1) * (10 - b)

private theorem zero_mem_of_sum {B : Finset ℕ} {h : ℕ} (hz : 0 ∈ (h + 1) • B) :
    0 ∈ B := by
  rw [succ_nsmul, Finset.mem_add] at hz
  obtain ⟨x, _, y, hy, heq⟩ := hz
  have : y = 0 := by omega
  simpa [this] using hy

private theorem one_mem_of_sum {B : Finset ℕ} {h : ℕ} (ho : 1 ∈ h • B) :
    1 ∈ B := by
  induction h with
  | zero => simp at ho
  | succ h ih =>
    rw [succ_nsmul, Finset.mem_add] at ho
    obtain ⟨x, hx, y, hy, heq⟩ := ho
    by_cases hy1 : y = 1
    · simpa [hy1] using hy
    · have hx1 : x = 1 := by omega
      exact ih (hx1 ▸ hx)

private theorem four_set_shape {B : Finset ℕ} (hcard : B.card = 4)
    (hzero : 0 ∈ B) (hone : 1 ∈ B) :
    ∃ b c : ℕ, 2 ≤ b ∧ b < c ∧ B = {0, 1, b, c} := by
  let rest := (B.erase 0).erase 1
  have hone' : 1 ∈ B.erase 0 := Finset.mem_erase.mpr ⟨by decide, hone⟩
  have hrest : rest.card = 2 := by
    dsimp [rest]
    rw [Finset.card_erase_of_mem hone', Finset.card_erase_of_mem hzero, hcard]
  obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp hrest
  have xmem : x ∈ rest := by simp [hpair]
  have ymem : y ∈ rest := by simp [hpair]
  have hx := Finset.mem_erase.mp xmem
  have hy := Finset.mem_erase.mp ymem
  have hx0 := (Finset.mem_erase.mp hx.2).1
  have hy0 := (Finset.mem_erase.mp hy.2).1
  have hB : B = {0, 1, x, y} := by
    calc
      B = insert 0 (B.erase 0) := (Finset.insert_erase hzero).symm
      _ = insert 0 (insert 1 rest) := by
        change _ = insert 0 (insert 1 ((B.erase 0).erase 1))
        rw [Finset.insert_erase hone']
      _ = _ := by rw [hpair]
  by_cases hlt : x < y
  · exact ⟨x, y, by omega, hlt, hB⟩
  · refine ⟨y, x, by omega, by omega, ?_⟩
    rw [hB, Finset.pair_comm x y]

/-- Counts of the three nonzero generators, with the remaining summands equal to zero. -/
private theorem counts_of_mem {h x b c : ℕ} (hx : x ∈ h • ({0, 1, b, c} : Finset ℕ)) :
    ∃ p q r : ℕ, p + q + r ≤ h ∧ x = p + q * b + r * c := by
  induction h generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    exact ⟨0, 0, 0, by simp [this]⟩
  | succ h ih =>
    rw [succ_nsmul, Finset.mem_add] at hx
    obtain ⟨y, hy, d, hd, heq⟩ := hx
    obtain ⟨p, q, r, hcount, hy'⟩ := ih hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨p, q, r, by omega, by omega⟩
    · exact ⟨p + 1, q, r, by omega, by omega⟩
    · exact ⟨p, q + 1, r, by omega, by simp only [Nat.add_mul, Nat.one_mul]; omega⟩
    · exact ⟨p, q, r + 1, by omega, by simp only [Nat.add_mul, Nat.one_mul]; omega⟩

private theorem count_eq_zero_of_lt {x d t : ℕ} (hxd : x < d) (ht : t * d ≤ x) :
    t = 0 := by
  by_contra hne
  have hmul := Nat.mul_le_mul_right d (show 1 ≤ t by omega)
  simp only [Nat.one_mul] at hmul
  omega

private theorem nine_missing {b c : ℕ} (hb : 10 ≤ b) (hc : b < c) :
    9 ∉ (8 : ℕ) • ({0, 1, b, c} : Finset ℕ) := by
  intro hnine
  obtain ⟨p, q, r, hcount, heq⟩ := counts_of_mem hnine
  have hq : q = 0 := count_eq_zero_of_lt (by omega : 9 < b) (by omega)
  have hr : r = 0 := count_eq_zero_of_lt (by omega : 9 < c) (by omega)
  simp [hq, hr] at heq
  omega

private theorem gap_le {b : ℕ} (hb : 2 ≤ b) (hb' : b ≤ 9) : firstGap b ≤ 29 := by
  interval_cases b <;> decide

private theorem gap_missing {b c : ℕ} (hb : 2 ≤ b) (hb' : b ≤ 9)
    (hc : firstGap b < c) : firstGap b ∉ (8 : ℕ) • ({0, 1, b, c} : Finset ℕ) := by
  intro hmem
  obtain ⟨p, q, r, hcount, heq⟩ := counts_of_mem hmem
  have hr : r = 0 := count_eq_zero_of_lt hc (by omega)
  simp only [hr, Nat.zero_mul, Nat.add_zero] at heq
  let t := 10 - b
  have ht : t + b = 10 := by dsimp [t]; omega
  have hgap : firstGap b = 9 + t * (b - 1) := by
    unfold firstGap t
    rw [Nat.mul_comm (b - 1)]
  have split_mul (i : ℕ) : i * b = i * (b - 1) + i := by
    calc
      i * b = i * ((b - 1) + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
      _ = i * (b - 1) + i := by rw [Nat.mul_add, Nat.mul_one]
  by_cases hq : q ≤ t
  · have hmul := Nat.mul_le_mul_right (b - 1) hq
    rw [split_mul q, hgap] at heq
    omega
  · have hmul := Nat.mul_le_mul_right b (show t + 1 ≤ q by omega)
    rw [Nat.add_mul, Nat.one_mul, split_mul t] at hmul
    omega

private theorem search_bound {B : Finset ℕ} (hcard : B.card = 4)
    (hcover : ∀ i : ℕ, i ≤ 90 → i ∈ (8 : ℕ) • B) :
    ∃ b c : ℕ, 2 ≤ b ∧ b ≤ 9 ∧ b < c ∧ c ≤ firstGap b ∧ B = {0, 1, b, c} := by
  obtain ⟨b, c, hb, hbc, rfl⟩ := four_set_shape hcard
    (zero_mem_of_sum (h := 7) (hcover 0 (by decide))) (one_mem_of_sum (hcover 1 (by decide)))
  have hb' : b ≤ 9 := by
    by_contra hlarge
    exact nine_missing (by omega) hbc (hcover 9 (by decide))
  have hc : c ≤ firstGap b := by
    by_contra hlarge
    have hgap := gap_le hb hb'
    exact gap_missing hb hb' (by omega) (hcover _ (by omega))
  exact ⟨b, c, hb, hb', hbc, hc, rfl⟩

/-- Bit i encodes membership of i in the iterated sumset of {0,a,b,c}. -/
private def sumsetBits (a b c : ℕ) : ℕ → ℕ
  | 0 => 1
  | h + 1 =>
    let bits := sumsetBits a b c h
    bits ||| (bits <<< a) ||| (bits <<< b) ||| (bits <<< c)

private theorem testBit_sumsetBits (a b c h i : ℕ) :
    (sumsetBits a b c h).testBit i = true ↔ i ∈ h • ({0, a, b, c} : Finset ℕ) := by
  induction h generalizing i with
  | zero => simp [sumsetBits, Nat.testBit_one_eq_true_iff_self_eq_zero]
  | succ h ih =>
    simp only [sumsetBits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, succ_nsmul, Finset.mem_add,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hbit
      rcases hbit with ((hzero | ⟨ha, hbit⟩) | ⟨hb, hbit⟩) | ⟨hc, hbit⟩
      · exact ⟨i, hzero, 0, Or.inl rfl, by omega⟩
      · exact ⟨i - a, hbit, a, Or.inr (Or.inl rfl), by omega⟩
      · exact ⟨i - b, hbit, b, Or.inr (Or.inr (Or.inl rfl)), by omega⟩
      · exact ⟨i - c, hbit, c, Or.inr (Or.inr (Or.inr rfl)), by omega⟩
    · rintro ⟨x, hx, d, hd, rfl⟩
      rcases hd with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inl (by simpa using hx)))
      · exact Or.inl (Or.inl (Or.inr ⟨by omega, by simpa using hx⟩))
      · exact Or.inl (Or.inr ⟨by omega, by simpa using hx⟩)
      · exact Or.inr ⟨by omega, by simpa using hx⟩

private def covers (bits start length : ℕ) : Bool :=
  (List.range length).all fun i => bits.testBit (start + i)

private theorem covers_iff (bits start length : ℕ) :
    covers bits start length = true ↔ ∀ i < length, bits.testBit (start + i) = true := by
  simp [covers]

private def rejectsSearchPair (b c : ℕ) : Bool :=
  if 2 ≤ b ∧ b < c ∧ c ≤ firstGap b then !(covers (sumsetBits 1 b c 8) 0 91) else true

set_option maxRecDepth 4096 in
private theorem search_certificate :
    (List.range 10).all (fun b => (List.range 30).all (rejectsSearchPair b)) = true := by
  decide

private theorem nonnegative_no_cover {B : Finset ℕ} (hcard : B.card = 4)
    (hcover : ∀ i : ℕ, i ≤ 90 → i ∈ (8 : ℕ) • B) : False := by
  obtain ⟨b, c, hb, hb', hbc, hc, rfl⟩ := search_bound hcard hcover
  have hgap := gap_le hb hb'
  have hreject := List.all_eq_true.mp
    (List.all_eq_true.mp search_certificate b (List.mem_range.mpr (by omega)))
    c (List.mem_range.mpr (by omega))
  have hbits : covers (sumsetBits 1 b c 8) 0 91 = true := by
    apply (covers_iff _ _ _).mpr
    intro i hi
    rw [Nat.zero_add, testBit_sumsetBits]
    exact hcover i (by omega)
  simp [rejectsSearchPair, hb, hbc, hc, hbits] at hreject

private def signedBasis : Finset ℤ := {-4, 1, 13, 14}

private theorem signed_generator (d : ℤ) :
    d ∈ signedBasis ↔ ∃ a ∈ ({0, 5, 17, 18} : Finset ℕ), d = (a : ℤ) - 4 := by
  simp only [signedBasis, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨0, Or.inl rfl, by decide⟩
    · exact ⟨5, Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨17, Or.inr (Or.inr (Or.inl rfl)), by decide⟩
    · exact ⟨18, Or.inr (Or.inr (Or.inr rfl)), by decide⟩
  · rintro ⟨a, ha, rfl⟩
    rcases ha with rfl | rfl | rfl | rfl <;> decide

private theorem signed_sum (h : ℕ) (x : ℤ) :
    x ∈ h • signedBasis ↔
      ∃ i ∈ h • ({0, 5, 17, 18} : Finset ℕ), x = (i : ℤ) - 4 * (h : ℤ) := by
  induction h generalizing x with
  | zero =>
    simp
  | succ h ih =>
    constructor
    · intro hx
      rw [succ_nsmul, Finset.mem_add] at hx
      obtain ⟨y, hy, d, hd, rfl⟩ := hx
      obtain ⟨i, hi, rfl⟩ := (ih y).mp hy
      obtain ⟨a, ha, rfl⟩ := (signed_generator d).mp hd
      refine ⟨i + a, ?_, by push_cast; omega⟩
      rw [succ_nsmul, Finset.mem_add]
      exact ⟨i, hi, a, ha, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rw [succ_nsmul, Finset.mem_add] at hi ⊢
      obtain ⟨j, hj, a, ha, rfl⟩ := hi
      exact ⟨(j : ℤ) - 4 * (h : ℤ), (ih _).mpr ⟨j, hj, rfl⟩,
        (a : ℤ) - 4, (signed_generator _).mpr ⟨a, ha, rfl⟩, by push_cast; omega⟩

section

set_option maxRecDepth 4096

private theorem signed_mem_iff (i : ℕ) :
    (i : ℤ) ∈ (8 : ℕ) • signedBasis ↔ (sumsetBits 5 17 18 8).testBit (32 + i) = true := by
  rw [signed_sum, testBit_sumsetBits]
  constructor
  · rintro ⟨j, hj, heq⟩
    have : j = 32 + i := by omega
    simpa [this] using hj
  · intro hi
    exact ⟨32 + i, hi, by push_cast; omega⟩

private theorem signed_cover (i : ℕ) (hi : i ≤ 99) : (i : ℤ) ∈ (8 : ℕ) • signedBasis := by
  have hcert : covers (sumsetBits 5 17 18 8) 32 100 = true := by decide
  exact (signed_mem_iff i).mpr ((covers_iff _ _ _).mp hcert i (by omega))

private theorem signed_endpoint : segmentLength 8 signedBasis = 99 := by
  have hmissing : (100 : ℤ) ∉ (8 : ℕ) • signedBasis := by
    rw [show (100 : ℤ) = ((100 : ℕ) : ℤ) by rfl, signed_mem_iff]
    decide
  have hupper : ∀ n : ℕ, (∀ i : ℕ, i ≤ n → (i : ℤ) ∈ (8 : ℕ) • signedBasis) → n ≤ 99 := by
    intro n hcover
    by_contra hn
    exact hmissing (hcover 100 (by omega))
  unfold segmentLength
  exact le_antisymm (csSup_le ⟨99, signed_cover⟩ hupper)
    (le_csSup ⟨99, fun _ hn => hupper _ hn⟩ signed_cover)

private theorem nonnegative_endpoint : nonnegativeMaximum 8 4 = 89 := by
  have hcert : covers (sumsetBits 1 9 14 8) 0 90 = true := by decide
  have hcover : ∀ i : ℕ, i ≤ 89 → i ∈ (8 : ℕ) • ({0, 1, 9, 14} : Finset ℕ) := by
    intro i hi
    apply (testBit_sumsetBits 1 9 14 8 i).mp
    simpa using (covers_iff _ _ _).mp hcert i (by omega)
  unfold nonnegativeMaximum
  have hlower : 89 ∈ {n : ℕ | ∃ B : Finset ℕ, B.card = 4 ∧
      ∀ i : ℕ, i ≤ n → i ∈ (8 : ℕ) • B} := ⟨{0, 1, 9, 14}, by decide, hcover⟩
  have hupper : ∀ n ∈ {n : ℕ | ∃ B : Finset ℕ, B.card = 4 ∧
      ∀ i : ℕ, i ≤ n → i ∈ (8 : ℕ) • B}, n ≤ 89 := by
    rintro n ⟨B, hcard, hB⟩
    by_contra hn
    exact nonnegative_no_cover hcard (fun i hi => hB i (by omega))
  exact le_antisymm (csSup_le ⟨89, hlower⟩ hupper) (le_csSup ⟨89, hupper⟩ hlower)

/-- Statement (1) is false at h=8 and k=4, where the signed and nonnegative endpoints are 99 and 89. -/
theorem result : ¬ claim := by
  intro hclaim
  have hle := hclaim 8 4 (by decide) (by decide) signedBasis (by decide)
    ⟨-4, by decide, by decide⟩ (signed_cover 0 (by decide))
  rw [signed_endpoint, nonnegative_endpoint] at hle
  omega

end

end D5.S3.Arith.Additive.NathansonAdditiveHBasisWeakRefutation
