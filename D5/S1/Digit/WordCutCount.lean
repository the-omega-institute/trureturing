/- GID: D5/S1/Digit/WordCutCount
   generality: G
   mirror-B: D5/B/S1/Digit/WordCutCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Coincidences and exact number of distinct prefix-suffix cuts of a word written in a fixed number of digits. -/
import Mathlib.Data.Nat.Digits.Lemmas

set_option autoImplicit false

namespace D5.S1.Digit.WordCutCount

/-- The cut after the first `c` of `N` base-`B` digits: the value of the leading `c` digits
and the value of the remaining `N - c` digits. -/
def cut (B N w c : ℕ) : ℕ × ℕ := (w / B ^ (N - c), w % B ^ (N - c))

/-- Up to `N`, the digit count is the threshold at which the powers of the base exceed the word;
this includes the bases zero and one, where the only word is zero. -/
private theorem digit_count_le_iff {B N w k : ℕ} (hw : w < B ^ N) (hk : k ≤ N) :
    (Nat.digits B w).length ≤ k ↔ w < B ^ k := by
  by_cases hB : 1 < B
  · exact Nat.digits_length_le_iff hB w
  · obtain rfl | rfl : B = 0 ∨ B = 1 := by omega
    · obtain rfl : N = 0 := by
        by_contra hN
        simp [hN] at hw
      obtain rfl : k = 0 := by omega
      obtain rfl : w = 0 := by simpa using hw
      simp
    · obtain rfl : w = 0 := by simpa using hw
      simp

/-- Two cuts with the same prefix have prefix zero: the later prefix is the earlier one followed by
further digits, so a positive prefix grows strictly. -/
private theorem prefix_eq_zero {B N w c d : ℕ} (hw : w < B ^ N) (hcd : c < d) (hd : d ≤ N)
    (h : w / B ^ (N - c) = w / B ^ (N - d)) : w / B ^ (N - d) = 0 := by
  by_contra hne
  have hpos : 0 < w / B ^ (N - d) := Nat.pos_of_ne_zero hne
  have hB : 1 < B := by
    by_contra hB
    obtain rfl | rfl : B = 0 ∨ B = 1 := by omega
    · have : N ≠ 0 := by omega
      simp [this] at hw
    · obtain rfl : w = 0 := by simpa using hw
      simp at hne
  have hsplit : B ^ (N - c) = B ^ (N - d) * B ^ (d - c) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit, ← Nat.div_div_eq_div_mul] at h
  have hgrow : 1 < B ^ (d - c) := Nat.one_lt_pow (by omega) hB
  exact (Nat.div_lt_self hpos hgrow).ne h

private theorem cut_eq_iff {B N w c d : ℕ} (hw : w < B ^ N) (hcd : c < d) (hd : d ≤ N) :
    cut B N w c = cut B N w d ↔ d ≤ N - (Nat.digits B w).length := by
  have hs : (Nat.digits B w).length ≤ N := (digit_count_le_iff hw le_rfl).2 hw
  constructor
  · intro h
    have hzero := prefix_eq_zero hw hcd hd (congrArg Prod.fst h)
    have hB : 0 < B ^ (N - d) := by
      rcases Nat.eq_zero_or_pos B with rfl | hB
      · have : N ≠ 0 := by omega
        simp [this] at hw
      · exact Nat.pow_pos hB
    have hlt : w < B ^ (N - d) := (Nat.div_eq_zero_iff_lt hB).1 hzero
    have := (digit_count_le_iff hw (Nat.sub_le N d)).2 hlt
    omega
  · intro h
    have small : ∀ e, e ≤ N - (Nat.digits B w).length → cut B N w e = (0, w) := by
      intro e he
      have hlt : w < B ^ (N - e) :=
        (digit_count_le_iff hw (Nat.sub_le N e)).1 (by omega)
      rw [cut, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
    rw [small c (by omega), small d h]

/-- Let `w < B ^ N` be a word of `N` base-`B` digits and let `s` be its number of digits without
leading zeros (`s = 0` for `w = 0`). Two cuts `c < d ≤ N` give the same prefix-suffix pair exactly
when `d ≤ N - s`; the `N + 1` cuts give exactly `s + 1` distinct pairs; and for `N ≥ 1` they are
pairwise distinct exactly when the leading digit is nonzero, that is `B ^ (N - 1) ≤ w`. -/
theorem cut_coincidences_and_count (B N w : ℕ) (hw : w < B ^ N) :
    (∀ c d : ℕ, c < d → d ≤ N →
      (cut B N w c = cut B N w d ↔ d ≤ N - (Nat.digits B w).length)) ∧
    ((Finset.range (N + 1)).image (cut B N w)).card = (Nat.digits B w).length + 1 ∧
    (1 ≤ N → (Set.InjOn (cut B N w) (Finset.range (N + 1)) ↔ B ^ (N - 1) ≤ w)) := by
  have hs : (Nat.digits B w).length ≤ N := (digit_count_le_iff hw le_rfl).2 hw
  refine ⟨fun c d hcd hd => cut_eq_iff hw hcd hd, ?_, fun hN => ?_⟩
  · have himage : (Finset.range (N + 1)).image (cut B N w) =
        (Finset.Icc (N - (Nat.digits B w).length) N).image (cut B N w) := by
      apply Finset.Subset.antisymm
      · intro p hp
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hp
        rw [Finset.mem_range] at hc
        rcases lt_or_ge c (N - (Nat.digits B w).length) with hlt | hge
        · exact Finset.mem_image.2 ⟨N - (Nat.digits B w).length,
            Finset.mem_Icc.2 ⟨le_rfl, Nat.sub_le _ _⟩,
            ((cut_eq_iff hw hlt (Nat.sub_le _ _)).2 le_rfl).symm⟩
        · exact Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨hge, by omega⟩)
      · refine Finset.image_subset_image fun c hc => ?_
        rw [Finset.mem_Icc] at hc
        exact Finset.mem_range.2 (by omega)
    have hinj : Set.InjOn (cut B N w) (Finset.Icc (N - (Nat.digits B w).length) N) := by
      intro c hc d hd h
      rw [Finset.mem_coe, Finset.mem_Icc] at hc hd
      rcases lt_trichotomy c d with hlt | heq | hlt
      · have := (cut_eq_iff hw hlt hd.2).1 h
        omega
      · exact heq
      · have := (cut_eq_iff hw hlt hc.2).1 h.symm
        omega
    rw [himage, Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  · have hfirst := cut_eq_iff hw Nat.zero_lt_one hN
    have hlead := digit_count_le_iff hw (Nat.sub_le N 1)
    constructor
    · intro hinj
      by_contra hlt
      have hle := hlead.2 (not_le.1 hlt)
      have h01 : (0 : ℕ) = 1 := hinj (by simp) (by simp; omega) (hfirst.2 (by omega))
      omega
    · intro hle c hc d hd h
      rw [Finset.mem_coe, Finset.mem_range] at hc hd
      have hlong : ¬ (Nat.digits B w).length ≤ N - 1 := fun hshort =>
        absurd (hlead.1 hshort) (not_lt.2 hle)
      rcases lt_trichotomy c d with hlt | heq | hlt
      · have := (cut_eq_iff hw hlt (by omega)).1 h
        omega
      · exact heq
      · have := (cut_eq_iff hw hlt (by omega)).1 h.symm
        omega

end D5.S1.Digit.WordCutCount
