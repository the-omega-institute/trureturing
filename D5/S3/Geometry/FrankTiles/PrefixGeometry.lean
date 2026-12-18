/- GID: D5/S3/Geometry/FrankTiles/PrefixGeometry
   generality: I
   mirror-B: D5/B/S3/Geometry/FrankTiles/PrefixGeometry
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Lattice spacing and uniform counts of prefix images entering a real interval. -/

import D5.S3.Geometry.FrankTiles.IntegerOverlaps
import Mathlib.Data.Int.Interval
import Mathlib.Topology.MetricSpace.Bounded

/-! Lattice spacing and uniform counts of prefix images entering a real interval. -/

set_option autoImplicit false

open scoped BigOperators

namespace FrankContact

open FrankAbsorption

noncomputable section

/-- Ordered chronological words. The first labels the point and the second labels
the point minus the signed displacement. They determine every intervening state. -/
abbrev Prefix (n : ℕ) := Word n × Word n

/-- In a real base-three prefix the first digit is the most significant. -/
def prefixValue (k : ℕ) {n : ℕ} (w : Word n) : ℤ :=
  wordValue k (fun i => w i.rev)

private theorem prefixValue_mod_injective (k n : ℕ) :
    Function.Injective (fun w : Word n => prefixValue k w % (3 : ℤ) ^ n) := by
  intro v w h
  have he := wordValue_mod_injective k n h
  funext i
  simpa using congrFun he i.rev

private theorem prefixValue_zero (k : ℕ) (w : Word 0) : prefixValue k w = 0 := by
  simp [prefixValue, wordValue, ternaryValue]

private theorem prefixValue_succ (k : ℕ) {n : ℕ} (w : Word (n + 1)) :
    prefixValue k w = (3 : ℤ) ^ n * digitValue k (w 0) +
      prefixValue k (Fin.tail w) := by
  unfold prefixValue wordValue ternaryValue
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.rev_castSucc, Fin.tail, Fin.val_last, Fin.rev_last]
  ring

def prefixEnd (k : ℕ) (s : ℤ) {n : ℕ} (p : Prefix n) : ℤ :=
  (3 : ℤ) ^ n * s + prefixValue k p.2 - prefixValue k p.1

@[simp] theorem prefixEnd_zero (k : ℕ) (s : ℤ) (p : Prefix 0) : prefixEnd k s p = s := by
  simp [prefixEnd, prefixValue_zero]

theorem prefixEnd_succ (k : ℕ) (s : ℤ) {n : ℕ} (p : Prefix (n + 1)) :
    prefixEnd k s p =
      prefixEnd k (forwardDisplacement k s (p.2 0) (p.1 0))
        (Fin.tail p.1, Fin.tail p.2) := by
  simp only [prefixEnd, prefixValue_succ, forwardDisplacement, pow_succ]
  ring

/-- Fixing the initial state, the lattice translate and signed terminal state
determine the ordered words and hence the prefix. -/
theorem prefixValue_end_injective (k : ℕ) (s : ℤ) (n : ℕ) :
    Function.Injective (fun p : Prefix n => (prefixValue k p.1, prefixEnd k s p)) := by
  intro p q h
  have hX := congrArg Prod.fst h
  have ht := congrArg Prod.snd h
  change prefixValue k p.1 = prefixValue k q.1 at hX
  change prefixEnd k s p = prefixEnd k s q at ht
  have hY : prefixValue k p.2 = prefixValue k q.2 := by
    unfold prefixEnd at ht
    rw [hX] at ht
    omega
  apply Prod.ext
  · exact prefixValue_mod_injective k n (congrArg (fun z => z % (3 : ℤ) ^ n) hX)
  · exact prefixValue_mod_injective k n (congrArg (fun z => z % (3 : ℤ) ^ n) hY)

/-- The affine image of the actual terminal overlap under the specified prefix. -/
def prefixImage (k : ℕ) (s : ℤ) {n : ℕ} (p : Prefix n) : Set ℝ :=
  (fun z : ℝ => ((prefixValue k p.1 : ℝ) + z) / (3 : ℝ) ^ n) ''
    overlap k (prefixEnd k s p)

@[simp] theorem prefixImage_zero (k : ℕ) (s : ℤ) (p : Prefix 0) :
    prefixImage k s p = overlap k s := by
  simp [prefixImage, prefixValue_zero]

/-- The affine image is exactly the iterated graph image in forward edge order. -/
theorem prefixImage_succ (k : ℕ) (s : ℤ) {n : ℕ} (p : Prefix (n + 1)) :
    prefixImage k s p = (fun z : ℝ => ((digitValue k (p.1 0) : ℝ) + z) / 3) ''
      prefixImage k (forwardDisplacement k s (p.2 0) (p.1 0))
        (Fin.tail p.1, Fin.tail p.2) := by
  rw [prefixImage, prefixImage, prefixEnd_succ, Set.image_image]
  congr 1
  funext z
  dsimp only [Function.comp_apply]
  rw [prefixValue_succ]
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem prefixImage_subset_overlap (k : ℕ) (s : ℤ) {n : ℕ} (p : Prefix n) :
    prefixImage k s p ⊆ overlap k s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [prefixImage_succ]
    rintro x ⟨z, hz, rfl⟩
    apply (mem_overlap_iff_forward k s _).2
    refine ⟨p.2 0, p.1 0, ?_⟩
    convert ih _ _ hz using 1
    ring

private theorem tile_bounded (k : ℕ) : Bornology.IsBounded (tile k) :=
  (Metric.isBounded_Icc (-(1 / 2) : ℝ) ((modulus k : ℝ) / 2)).subset (fun _ hx => tile_bounds k hx)

/-- Any two first-word translates meeting a set of diameter at most `3⁻ⁿ`
are separated by at most `1 + diam K` in lattice coordinates. -/
private theorem prefix_translate_separation (k : ℕ) (s : ℤ) {n : ℕ} (p q : Prefix n)
    {U : Set ℝ} (hU : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ 1 / (3 : ℝ) ^ n)
    (hp : (prefixImage k s p ∩ U).Nonempty) (hq : (prefixImage k s q ∩ U).Nonempty) :
    |(prefixValue k p.1 : ℝ) - (prefixValue k q.1 : ℝ)| ≤ 1 + Metric.diam (tile k) := by
  rcases hp with ⟨x, ⟨a, ha, hax⟩, hx⟩
  rcases hq with ⟨y, ⟨b, hb, hby⟩, hy⟩
  have h₁ := hU x hx y hy
  have h₂ := Metric.dist_le_diam_of_mem (tile_bounded k) ha.1 hb.1
  rw [Real.dist_eq] at h₁ h₂
  have hpow : (0 : ℝ) < 3 ^ n := by positivity
  have hx' := (div_eq_iff hpow.ne').mp hax
  have hy' := (div_eq_iff hpow.ne').mp hby
  have h₃ : (3 : ℝ) ^ n * |x - y| ≤ 1 := by
    simpa [mul_comm] using (le_div_iff₀ hpow).mp h₁
  have heq : (prefixValue k p.1 : ℝ) - (prefixValue k q.1 : ℝ) =
      (3 : ℝ) ^ n * (x - y) + (b - a) := by linarith only [hx', hy', mul_sub ((3 : ℝ) ^ n) x y]
  rw [heq]
  calc
    _ ≤ |(3 : ℝ) ^ n * (x - y)| + |b - a| := abs_add_le ..
    _ ≤ _ := by simpa [abs_mul, abs_of_pos hpow, abs_sub_comm b a] using add_le_add h₃ h₂

/-- Integer states in the symmetric range, excluding the zero displacement. -/
def signedStates (R : ℤ) : Finset ℤ := (Finset.Icc (-R) R).erase 0

@[simp] theorem mem_signedStates (R t : ℤ) :
    t ∈ signedStates R ↔ t ≠ 0 ∧ -R ≤ t ∧ t ≤ R := by
  simp [signedStates]

private theorem signedStates_card (R : ℤ) (hR : 0 ≤ R) :
    (signedStates R).card = (2 * R).toNat := by
  have hz : (0 : ℤ) ∈ Finset.Icc (-R) R := Finset.mem_Icc.mpr (by omega)
  rw [signedStates, Finset.card_erase_of_mem hz, Int.card_Icc]
  omega

/-- All nonzero signed states of the original tile, including singleton overlaps. -/
def overlapStates (k : ℕ) : Finset ℤ := signedStates ((modulus k + 1) / 2)

theorem mem_overlapStates (k : ℕ) (t : ℤ) :
    t ∈ overlapStates k ↔ t ≠ 0 ∧ (overlap k t).Nonempty := by
  rw [overlapStates, mem_signedStates, overlap_nonempty_iff]
  have hR : 0 ≤ (modulus k + 1) / 2 := by unfold modulus; omega
  omega

/-- Signed lifts of the states used in the contact matrix. -/
def contactCoreStates (k : ℕ) : Finset ℤ := signedStates (modulus k / 2)

theorem contactCoreStates_card (k : ℕ) :
    (contactCoreStates k).card = 2 * size k := by
  have hR : 0 ≤ modulus k / 2 := by unfold modulus; omega
  rw [contactCoreStates, signedStates_card _ hR, size]
  omega

/-- Prefixes ending in the given signed states whose real images meet the test set. -/
def enteringPrefixes (k : ℕ) (s : ℤ) (n : ℕ) (states : Finset ℤ) (U : Set ℝ) :
    Finset (Prefix n) := by
  classical
  exact Finset.univ.filter fun p =>
    prefixEnd k s p ∈ states ∧ (prefixImage k s p ∩ U).Nonempty

@[simp] theorem mem_enteringPrefixes (k : ℕ) (s : ℤ) (n : ℕ) (states : Finset ℤ)
    (U : Set ℝ) (p : Prefix n) :
    p ∈ enteringPrefixes k s n states U ↔
      prefixEnd k s p ∈ states ∧ (prefixImage k s p ∩ U).Nonempty := by
  classical
  simp [enteringPrefixes]

private theorem card_int_le_floor_add_one (S : Finset ℤ) {D : ℝ}
    (hD : ∀ a ∈ S, ∀ b ∈ S, (a : ℝ) - (b : ℝ) ≤ D) :
    S.card ≤ ⌊D⌋₊ + 1 := by
  classical
  by_cases hS : S.Nonempty
  · let lo := S.min' hS
    let hi := S.max' hS
    have hspan : (hi - lo).toNat ≤ ⌊D⌋₊ := by
      have hle : lo ≤ hi := S.min'_le_max' hS
      apply Nat.le_floor
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hle), Int.cast_sub]
      exact hD hi (S.max'_mem hS) lo (S.min'_mem hS)
    calc
      S.card ≤ (Finset.Icc lo hi).card := by
        apply Finset.card_le_card
        intro z hz
        exact Finset.mem_Icc.mpr ⟨S.min'_le z hz, S.le_max' z hz⟩
      _ ≤ ⌊D⌋₊ + 1 := by rw [Int.card_Icc]; omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

/-- Uniform Euclidean multiplicity at level `n` in the original real tile.
The bound counts labelled prefixes even when their image sets coincide. -/
theorem enteringPrefixes_card_le (k : ℕ) (s : ℤ) (n : ℕ) (states : Finset ℤ)
    (U : Set ℝ) (hU : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ 1 / (3 : ℝ) ^ n) :
    (enteringPrefixes k s n states U).card ≤
      (⌊1 + Metric.diam (tile k)⌋₊ + 1) * states.card := by
  classical
  let P := enteringPrefixes k s n states U
  let S := P.image (fun p => prefixValue k p.1)
  have hS : S.card ≤ ⌊1 + Metric.diam (tile k)⌋₊ + 1 := by
    apply card_int_le_floor_add_one
    intro a ha b hb
    rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
    exact (le_abs_self _).trans (prefix_translate_separation k s p q hU
      ((mem_enteringPrefixes ..).mp hp).2 ((mem_enteringPrefixes ..).mp hq).2)
  calc
    P.card ≤ (S ×ˢ states).card := by
      apply Finset.card_le_card_of_injOn (fun p => (prefixValue k p.1, prefixEnd k s p))
      · intro p hp
        exact Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem _ hp, ((mem_enteringPrefixes ..).mp hp).1⟩
      · exact (prefixValue_end_injective k s n).injOn
    _ ≤ _ := by rw [Finset.card_product]; exact Nat.mul_le_mul_right _ hS

end

end FrankContact
