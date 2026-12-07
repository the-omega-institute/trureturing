/- GID: D5/S3/Combinatorics/Compositions/AffineScaledArndt
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/AffineScaledArndt
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact recurrence and rational enumeration of affine scaled Arndt compositions. -/

import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.Order.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.SetTheory.Cardinal.Finite

/-! # Affine scaled Arndt compositions

The first-pair decomposition gives a finite recurrence. The run-of-ones
bijection gives a rational formal power series with an explicit denominator.
-/

namespace D5.S3.Combinatorics.Compositions.AffineScaledArndt

/-- Test complete consecutive pairs, starting at the first part. -/
def Paired (s t : ℕ) (k : ℤ) : List ℕ → Prop
  | a :: b :: rest => (t : ℤ) * b + k < (s : ℤ) * a ∧ Paired s t k rest
  | _ => True

private instance pairedDecidable (s t : ℕ) (k : ℤ) (xs : List ℕ) : Decidable (Paired s t k xs) :=
  match xs with
  | _a :: _b :: rest => @instDecidableAnd _ _ (inferInstance) (pairedDecidable s t k rest)
  | [] => isTrue trivial
  | [_] => isTrue trivial

abbrev Affine (s t : ℕ) (k : ℤ) (n : ℕ) :=
  {c : Composition n // Paired s t k c.blocks}

def count (s t : ℕ) (k : ℤ) (n : ℕ) : ℕ :=
  Fintype.card (Affine s t k n)

/-- The count of admissible first pairs of combined weight w. -/
def pairCount (s t : ℕ) (k : ℤ) (w : ℕ) : ℕ :=
  (min ((w : ℤ) - 1) (((s : ℤ) * w - k - 1) / ((s : ℤ) + t))).toNat

private theorem pairCount_bound {s t w b : ℕ} {k : ℤ}
    (hst : 0 < s + t) (hb : 0 < b) :
    b ≤ pairCount s t k w ↔ b < w ∧ (t : ℤ) * b + k < (s : ℤ) * (w - b : ℕ) := by
  have hpos : (0 : ℤ) < (s : ℤ) + t := by omega
  have cast_min (x : ℤ) : b ≤ x.toNat ↔ (b : ℤ) ≤ x := by omega
  rw [pairCount, cast_min, le_min_iff, Int.le_ediv_iff_mul_le hpos]
  have hlinear : (↑b : ℤ) * (↑s + ↑t) = ↑s * ↑b + ↑t * ↑b := by ring
  rw [hlinear]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hbw : b < w := by omega
    refine ⟨hbw, ?_⟩
    rw [Nat.cast_sub hbw.le, mul_sub]
    omega
  · rintro ⟨hbw, h⟩
    rw [Nat.cast_sub hbw.le, mul_sub] at h
    exact ⟨by omega, by omega⟩

private theorem pairCount_of_lt_two {s t w : ℕ} {k : ℤ} (hw : w < 2) :
    pairCount s t k w = 0 := by
  unfold pairCount
  have h := min_le_left ((w : ℤ) - 1) (((s : ℤ) * w - k - 1) / ((s : ℤ) + t))
  omega

private abbrev FirstPair (s t : ℕ) (k : ℤ) (n : ℕ) :=
  Σ w : Fin (n + 1), Fin (pairCount s t k w) × Affine s t k (n - (w : ℕ))

private def splitFirst {s t n : ℕ} {k : ℤ} (hn : 0 < n) (hst : 0 < s + t)
    (c : Affine s t k n) : Option (FirstPair s t k n) := by
  obtain ⟨⟨xs, hp, hw⟩, hc⟩ := c
  rcases xs with _ | ⟨a, _ | ⟨b, xs⟩⟩
  · simp at hw
    omega
  · exact none
  · simp only [List.sum_cons] at hw
    have ha := hp (by simp : a ∈ a :: b :: xs)
    have hb := hp (by simp : b ∈ a :: b :: xs)
    change (t : ℤ) * b + k < (s : ℤ) * a ∧ Paired s t k xs at hc
    have hi : b ≤ pairCount s t k (a + b) :=
      (pairCount_bound hst hb).2 ⟨by omega, by simpa using hc.1⟩
    exact some ⟨⟨a + b, by omega⟩, ⟨b - 1, by change b - 1 < pairCount s t k (a+b); omega⟩,
      ⟨⟨xs, fun hm => hp (by simp [hm]), by change xs.sum = n - (a+b); omega⟩, hc.2⟩⟩

private def joinFirst {s t n : ℕ} {k : ℤ} (hn : 0 < n) (hst : 0 < s + t) :
    Option (FirstPair s t k n) → Affine s t k n
  | none => ⟨Composition.single n hn, trivial⟩
  | some ⟨w, i, c⟩ => by
    have hi := (pairCount_bound hst (Nat.succ_pos (i : ℕ))).1 (Nat.succ_le_of_lt i.isLt)
    exact ⟨⟨((w : ℕ) - ((i : ℕ) + 1)) :: ((i : ℕ) + 1) :: c.val.blocks, by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · omega
      · omega
      · exact c.val.blocks_pos hx, by
      simp only [List.sum_cons, Composition.blocks_sum]
      have := w.isLt
      omega⟩, hi.2, c.property⟩

private def firstPairEquiv {s t n : ℕ} {k : ℤ} (hn : 0 < n) (hst : 0 < s + t) :
    Affine s t k n ≃ Option (FirstPair s t k n) where
  toFun := splitFirst hn hst
  invFun := joinFirst hn hst
  left_inv := by
    rintro ⟨⟨xs, hp, hw⟩, hc⟩
    rcases xs with _ | ⟨a, _ | ⟨b, xs⟩⟩
    · simp at hw
      omega
    · simp at hw
      subst a
      rfl
    · have hb := hp (by simp : b ∈ a :: b :: xs)
      apply Subtype.ext
      apply Composition.ext
      change ((a + b) - ((b - 1) + 1)) :: ((b - 1) + 1) :: xs = a :: b :: xs
      have h : b - 1 + 1 = b := by omega
      rw [h, Nat.add_sub_cancel]
  right_inv := by
    rintro (_ | ⟨w, i, c⟩)
    · rfl
    · have hi := (pairCount_bound hst (Nat.succ_pos (i : ℕ))).1 (Nat.succ_le_of_lt i.isLt)
      have hw : (w : ℕ) - ((i : ℕ) + 1) + ((i : ℕ) + 1) = w := by omega
      change some _ = some _
      apply congrArg some
      apply Sigma.ext (Fin.ext hw)
      have fiber_ext {v w : Fin (n + 1)} (e : v = w)
          (p : Fin (pairCount s t k v) × Affine s t k (n - (v : ℕ)))
          (q : Fin (pairCount s t k w) × Affine s t k (n - (w : ℕ)))
          (hi : (p.1 : ℕ) = (q.1 : ℕ)) (hc : p.2.val.blocks = q.2.val.blocks) :
          HEq p q := by
        subst w
        exact heq_of_eq (Prod.ext (Fin.ext hi) (Subtype.ext (Composition.ext hc)))
      exact fiber_ext (Fin.ext hw) _ _ (Nat.add_sub_cancel _ _) rfl

theorem count_zero (s t : ℕ) (k : ℤ) : count s t k 0 = 1 := by
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨Composition.ones 0, trivial⟩, ?_⟩
  intro c
  apply Subtype.ext
  apply Composition.ext
  exact (Composition.blocks_eq_nil c.val).mpr rfl

private theorem count_recurrence_range {s t n : ℕ} {k : ℤ} (hs : 0 < s) (ht : 0 < t) (hn : 0 < n) :
    count s t k n =
      1 + ∑ w ∈ Finset.range (n + 1), pairCount s t k w * count s t k (n - w) := by
  classical
  have hst : 0 < s + t := by omega
  unfold count
  rw [Fintype.card_congr (firstPairEquiv hn hst), Fintype.card_option,
    Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [Nat.add_comm]
  exact congrArg (1 + ·) (Fin.sum_univ_eq_sum_range
    (fun w => pairCount s t k w * Fintype.card (Affine s t k (n - w))) (n + 1))

/-- The singleton contributes one and each first pair contributes a copy of the
family of tails of complementary weight. -/
theorem count_recurrence {s t n : ℕ} {k : ℤ} (hs : 0 < s) (ht : 0 < t) (hn : 0 < n) :
    count s t k n =
      1 + ∑ w ∈ Finset.Icc 2 n, pairCount s t k w * count s t k (n - w) := by
  rw [count_recurrence_range hs ht hn]
  congr 1
  symm
  refine Finset.sum_subset (fun w hw => ?_) (fun w hw hnot => ?_)
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hw).2)
  · have hw' : w ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hw)
    have hsmall : w < 2 := by
      by_contra h
      exact hnot (Finset.mem_Icc.mpr ⟨by omega, hw'⟩)
    rw [pairCount_of_lt_two hsmall, zero_mul]

/-- Smallest permitted positive first part for the given second part. -/
private def minimumFirst (s t : ℕ) (k : ℤ) (b : ℕ) : ℕ :=
  (((t : ℤ) * b + k) / s).toNat + 1

private theorem minimumFirst_le {s t a b : ℕ} {k : ℤ} (hs : 0 < s) (ha : 0 < a) :
    minimumFirst s t k b ≤ a ↔ (t : ℤ) * b + k < (s : ℤ) * a := by
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  rw [mul_comm (s : ℤ), ← Int.ediv_lt_iff_lt_mul hs']
  unfold minimumFirst
  omega

private def marker (s t : ℕ) (k : ℤ) (b : ℕ) : ℕ :=
  b + minimumFirst s t k b

private theorem marker_gt_one {s t b : ℕ} {k : ℤ} (hb : 0 < b) :
    1 < marker s t k b := by
  unfold marker minimumFirst
  omega

private theorem marker_strictMono {s t : ℕ} {k : ℤ} (hs : 0 < s) :
    StrictMono (marker s t k) := by
  intro a b hab
  have hab' : (a : ℤ) ≤ b := by exact_mod_cast hab.le
  have ht' : (0 : ℤ) ≤ t := by omega
  have hn : (t : ℤ) * a + k ≤ (t : ℤ) * b + k :=
    by simpa [add_comm] using add_le_add_right (mul_le_mul_of_nonneg_left hab' ht') k
  have hd := Int.ediv_le_ediv (show (0 : ℤ) < s by exact_mod_cast hs) hn
  unfold marker minimumFirst
  omega

def cutoff (s t : ℕ) (k : ℤ) : ℕ :=
  (((s : ℤ) - k - 1) / t).toNat

private def firstInProgression (s t : ℕ) (k : ℤ) (r : ℕ) : ℕ :=
  marker s t k (cutoff s t k + r)

private theorem minimumFirst_one {s t b : ℕ} {k : ℤ} (hs : 0 < s) (ht : 0 < t)
    (hb : 0 < b) : minimumFirst s t k b = 1 ↔ b ≤ cutoff s t k := by
  have hm : 1 ≤ minimumFirst s t k b := Nat.succ_le_succ (Nat.zero_le _)
  have ht' : (0 : ℤ) < t := by exact_mod_cast ht
  calc
    minimumFirst s t k b = 1 ↔ minimumFirst s t k b ≤ 1 :=
      ⟨fun h => h.le, fun h => le_antisymm h hm⟩
    _ ↔ b ≤ cutoff s t k := ?_
  rw [minimumFirst_le hs (by decide)]
  have hcast (x : ℤ) : b ≤ x.toNat ↔ (b : ℤ) ≤ x := by omega
  rw [cutoff, hcast, Int.le_ediv_iff_mul_le ht', mul_comm (b : ℤ)]
  simp only [Nat.cast_one, mul_one]
  omega

private theorem marker_shift {s t b q : ℕ} {k : ℤ} (hs : 0 < s) (ht : 0 < t)
    (hb : cutoff s t k < b) :
    marker s t k (b + q * s) = marker s t k b + q * (s + t) := by
  have hb' : 0 < b := by omega
  have hq : cutoff s t k < b + q * s := by omega
  have hd (c : ℕ) (hc : cutoff s t k < c) : 0 ≤ ((t : ℤ) * c + k) / s := by
    have hne := (minimumFirst_one hs ht (by omega : 0 < c)).not.mpr (by omega : ¬ c ≤ cutoff s t k)
    unfold minimumFirst at hne
    omega
  have shift : ((t : ℤ) * (↑(b + q * s) : ℤ) + k) / s =
      ((t : ℤ) * b + k) / s + t * q := by
    push_cast
    rw [show (t : ℤ) * (↑b + ↑q * ↑s) + k = ((t : ℤ) * b + k) + (t * q) * s by ring]
    exact Int.add_mul_ediv_right _ _ (by exact_mod_cast hs.ne')
  unfold marker minimumFirst
  have hd₁ := Int.toNat_of_nonneg (hd b hb)
  have hd₂ := Int.toNat_of_nonneg (hd (b + q * s) hq)
  rw [Nat.mul_add]
  have hcast : ((((t : ℤ) * ↑(b + q * s) + k) / ↑s).toNat : ℤ) =
      ((((t : ℤ) * ↑b + k) / ↑s).toNat : ℤ) + ↑(q * t) := by
    rw [hd₂, hd₁, shift]
    norm_cast
    rw [Nat.mul_comm t q]
  omega

/-- The part 1 and the markers of all positive second parts. -/
private def IsMarkerPart (s t : ℕ) (k : ℤ) (d : ℕ) : Prop :=
  d = 1 ∨ ∃ b : ℕ, 0 < b ∧ marker s t k b = d

/-- The explicit finite description of the permitted parts. -/
private def IsAllowedPart (s t : ℕ) (k : ℤ) (d : ℕ) : Prop :=
  (1 ≤ d ∧ d ≤ cutoff s t k + 1) ∨
    ∃ r q : ℕ, 1 ≤ r ∧ r ≤ s ∧ d = firstInProgression s t k r + q * (s + t)

private theorem marker_part_iff {s t d : ℕ} {k : ℤ} (hs : 0 < s) (ht : 0 < t) :
    IsMarkerPart s t k d ↔ IsAllowedPart s t k d := by
  constructor
  · rintro (rfl | ⟨b, hb, rfl⟩)
    · exact Or.inl ⟨le_rfl, by omega⟩
    · by_cases h : b ≤ cutoff s t k
      · have hm := (minimumFirst_one hs ht hb).2 h
        exact Or.inl (by unfold marker; omega)
      · let c := b - cutoff s t k - 1
        have heq := Nat.mod_add_div c s
        have hlt := Nat.mod_lt c hs
        have hb' : b = (cutoff s t k + (c % s + 1)) + (c / s) * s := by
          dsimp [c] at heq ⊢
          rw [Nat.mul_comm s] at heq
          omega
        refine Or.inr ⟨c % s + 1, c / s, by omega, by omega, ?_⟩
        unfold firstInProgression
        conv_lhs => rw [hb']
        exact marker_shift hs ht (by omega)
  · rintro (⟨hd, hB⟩ | ⟨r, q, hr, _, rfl⟩)
    · by_cases h : d = 1
      · exact Or.inl h
      · have hb : 0 < d - 1 := by omega
        have hm := (minimumFirst_one (k := k) hs ht hb).2 (by omega)
        exact Or.inr ⟨d - 1, hb, by unfold marker; omega⟩
    · refine Or.inr ⟨cutoff s t k + r + q * s, by omega, ?_⟩
      exact marker_shift hs ht (by omega)

private def encode (s t : ℕ) (k : ℤ) : List ℕ → List ℕ
  | [] => []
  | [a] => List.replicate a 1
  | a :: b :: xs =>
    List.replicate (a - minimumFirst s t k b) 1 ++ marker s t k b :: encode s t k xs

private noncomputable def markerIndex (s t : ℕ) (k : ℤ) (d : ℕ) : ℕ := by
  classical
  exact if h : ∃ b : ℕ, 0 < b ∧ marker s t k b = d then h.choose else 0

private theorem markerIndex_marker {s t b : ℕ} {k : ℤ} (hs : 0 < s) (hb : 0 < b) :
    markerIndex s t k (marker s t k b) = b := by
  have h : ∃ c : ℕ, 0 < c ∧ marker s t k c = marker s t k b := ⟨b, hb, rfl⟩
  rw [markerIndex, dite_eq_left h]
  exact (marker_strictMono hs).injective h.choose_spec.2

private noncomputable def decode (s t : ℕ) (k : ℤ) : ℕ → List ℕ → List ℕ
  | u, [] => if u = 0 then [] else [u]
  | u, d :: xs =>
    if d = 1 then decode s t k (u + 1) xs
    else
      let b := markerIndex s t k d
      (u + minimumFirst s t k b) :: b :: decode s t k 0 xs

private theorem decode_replicate (s t : ℕ) (k : ℤ) (u v : ℕ) (xs : List ℕ) :
    decode s t k u (List.replicate v 1 ++ xs) = decode s t k (u + v) xs := by
  induction v generalizing u with
  | zero => simp
  | succ v ih =>
    rw [List.replicate_succ, List.cons_append, decode, ite_eq_left rfl, ih]
    congr 1
    omega

private def Positive (xs : List ℕ) : Prop := ∀ d ∈ xs, 0 < d

private theorem encode_spec {s t : ℕ} {k : ℤ} (hs : 0 < s) :
    ∀ xs, Positive xs → Paired s t k xs →
      (encode s t k xs).sum = xs.sum ∧
      (∀ d ∈ encode s t k xs, IsMarkerPart s t k d)
  | [], _, _ => by simp [encode]
  | [a], _, _ => by
    constructor
    · simp [encode, List.sum_replicate]
    · intro d hd
      exact Or.inl (List.eq_of_mem_replicate hd)
  | a :: b :: xs, hp, hc => by
    have ha := hp a (by simp)
    have hb := hp b (by simp)
    change (t : ℤ) * b + k < (s : ℤ) * a ∧ Paired s t k xs at hc
    have hm := (minimumFirst_le hs ha).2 hc.1
    obtain ⟨hw, hd⟩ := encode_spec hs xs (fun d h => hp d (by simp [h])) hc.2
    constructor
    · have sum_ones (m : ℕ) : (List.replicate m (1 : ℕ)).sum = m := by
        simp [List.sum_replicate]
      simp only [encode, List.sum_append, sum_ones, List.sum_cons, hw, marker]
      omega
    · intro d hd'
      simp only [encode, List.mem_append, List.mem_cons] at hd'
      rcases hd' with h | rfl | h
      · exact Or.inl (List.eq_of_mem_replicate h)
      · exact Or.inr ⟨b, hb, rfl⟩
      · exact hd d h

private theorem decode_encode {s t : ℕ} {k : ℤ} (hs : 0 < s) :
    ∀ xs, Positive xs → Paired s t k xs → decode s t k 0 (encode s t k xs) = xs
  | [], _, _ => by simp [encode, decode]
  | [a], hp, _ => by
    have ha := hp a (by simp)
    rw [encode, ← List.append_nil (List.replicate a 1), decode_replicate, decode]
    simp [ha.ne']
  | a :: b :: xs, hp, hc => by
    have ha := hp a (by simp)
    have hb := hp b (by simp)
    change (t : ℤ) * b + k < (s : ℤ) * a ∧ Paired s t k xs at hc
    have hm := (minimumFirst_le hs ha).2 hc.1
    have hne : marker s t k b ≠ 1 := ne_of_gt (marker_gt_one hb)
    rw [encode, decode_replicate, decode, ite_eq_right hne, markerIndex_marker hs hb,
      decode_encode hs xs (fun d h => hp d (by simp [h])) hc.2,
      zero_add]
    dsimp only
    rw [Nat.sub_add_cancel hm]

private theorem encode_surjective {s t : ℕ} {k : ℤ} (hs : 0 < s)
    (xs : List ℕ) (hp : ∀ d ∈ xs, IsMarkerPart s t k d) (u : ℕ) :
    ∃ ys, Positive ys ∧ Paired s t k ys ∧
      encode s t k ys = List.replicate u 1 ++ xs := by
  induction xs generalizing u with
  | nil =>
    cases u with
    | zero => exact ⟨[], by simp [Positive], trivial, rfl⟩
    | succ u =>
      exact ⟨[u + 1], by simp [Positive], trivial, by simp [encode]⟩
  | cons d xs ih =>
    have htail : ∀ e ∈ xs, IsMarkerPart s t k e := fun e he => hp e (by simp [he])
    rcases hp d (by simp) with he | ⟨b, hb, rfl⟩
    · subst d
      obtain ⟨ys, hy, hc, hx⟩ := ih htail (u + 1)
      exact ⟨ys, hy, hc, by rw [hx, List.replicate_succ', List.append_assoc]; rfl⟩
    · obtain ⟨ys, hy, hc, hx⟩ := ih htail 0
      let a := u + minimumFirst s t k b
      have ha : 0 < a := by unfold a minimumFirst; omega
      have hab : (t : ℤ) * b + k < (s : ℤ) * a := (minimumFirst_le hs ha).mp (by
        unfold a
        omega)
      refine ⟨a :: b :: ys, ?_, ⟨hab, hc⟩, ?_⟩
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | rfl | he
        · exact ha
        · exact hb
        · exact hy e he
      · simp only [encode, a, Nat.add_sub_cancel, hx, List.replicate_zero, List.nil_append]

private abbrev Allowed (s t : ℕ) (k : ℤ) (n : ℕ) :=
  {c : Composition n // ∀ d ∈ c.blocks, IsAllowedPart s t k d}

/-- The run-of-ones encoding identifies the affine compositions with compositions
whose parts lie in the explicit finite interval and periodic families. -/
private noncomputable def allowedEquiv {s t n : ℕ} {k : ℤ} (hs : 0 < s) (ht : 0 < t) :
    Affine s t k n ≃ Allowed s t k n := by
  let f (c : Affine s t k n) : Allowed s t k n := by
    obtain ⟨hw, hd⟩ := encode_spec hs c.val.blocks (fun _ h => c.val.blocks_pos h) c.property
    exact ⟨⟨encode s t k c.val.blocks, fun {d} h => by
      rcases hd d h with h' | ⟨b, hb, h'⟩
      · omega
      · have := marker_gt_one (s := s) (t := t) (k := k) hb
        omega, hw.trans c.val.blocks_sum⟩, fun d h => (marker_part_iff hs ht).mp (hd d h)⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    have he : encode s t k x.val.blocks = encode s t k y.val.blocks :=
      congrArg (fun (c : Allowed s t k n) => c.val.blocks) h
    apply Subtype.ext
    apply Composition.ext
    have hh := congrArg (decode s t k 0) he
    rw [decode_encode hs _ (fun _ hm => x.val.blocks_pos hm) x.property,
      decode_encode hs _ (fun _ hm => y.val.blocks_pos hm) y.property] at hh
    exact hh
  · intro c
    have hp : ∀ d ∈ c.val.blocks, IsMarkerPart s t k d :=
      fun d h => (marker_part_iff hs ht).mpr (c.property d h)
    obtain ⟨xs, hx, hc, he⟩ := encode_surjective hs c.val.blocks hp 0
    simp only [List.replicate_zero, List.nil_append] at he
    have hsx := (encode_spec hs xs hx hc).1
    rw [he, c.val.blocks_sum] at hsx
    refine ⟨⟨⟨xs, fun h => hx _ h, hsx.symm⟩, hc⟩, ?_⟩
    exact Subtype.ext (Composition.ext he)

private theorem firstInProgression_formula {s t r : ℕ} {k : ℤ} (hs : 0 < s) (ht : 0 < t)
    (hr : 0 < r) :
    (firstInProgression s t k r : ℤ) =
      cutoff s t k + r + ((t : ℤ) * (cutoff s t k + r) + k) / s + 1 := by
  have hne := (minimumFirst_one (s := s) (t := t) (k := k) hs ht
    (b := cutoff s t k + r) (by omega)).not.mpr (by omega)
  unfold minimumFirst at hne
  have hnonneg : 0 ≤ ((t : ℤ) * (↑(cutoff s t k + r) : ℤ) + k) / s := by omega
  unfold firstInProgression marker minimumFirst
  push_cast
  simp only [Nat.cast_add] at hnonneg
  rw [Int.toNat_of_nonneg hnonneg]
  omega

private theorem allowed_pos {s t d : ℕ} {k : ℤ} (hp : IsAllowedPart s t k d) :
    0 < d := by
  rcases hp with ⟨h, _⟩ | ⟨r, q, hr, _, rfl⟩
  · omega
  · unfold firstInProgression marker minimumFirst
    omega

private theorem progression_above_cutoff {s t r q : ℕ} {k : ℤ} (hr : 0 < r) :
    cutoff s t k + 1 < firstInProgression s t k r + q * (s + t) := by
  unfold firstInProgression marker minimumFirst
  omega

private theorem progression_unique {s t r j p q : ℕ} {k : ℤ}
    (hs : 0 < s) (ht : 0 < t) (hr : 1 ≤ r) (hrs : r ≤ s) (hj : 1 ≤ j) (hjs : j ≤ s)
    (h : firstInProgression s t k r + p * (s + t) =
      firstInProgression s t k j + q * (s + t)) : r = j := by
  unfold firstInProgression at h
  rw [← marker_shift hs ht (by omega), ← marker_shift hs ht (by omega)] at h
  have e := (marker_strictMono hs).injective h
  by_contra hne
  rcases lt_trichotomy p q with hlt | heq | hgt
  · have hmul := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at hmul
    omega
  · subst q
    omega
  · have hmul := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_mul] at hmul
    omega

private abbrev PartChoice (s t : ℕ) (k : ℤ) (w : ℕ) :=
  {_u : Unit // IsAllowedPart s t k w}

private abbrev AllowedHead (s t : ℕ) (k : ℤ) (n : ℕ) :=
  Σ w : Fin (n + 1), PartChoice s t k w × Allowed s t k (n - (w : ℕ))

private def allowedSplit {s t n : ℕ} {k : ℤ} (hn : 0 < n)
    (c : Allowed s t k n) : AllowedHead s t k n := by
  obtain ⟨⟨xs, hp, hw⟩, hc⟩ := c
  rcases xs with _ | ⟨a, xs⟩
  · simp at hw
    omega
  · simp only [List.sum_cons] at hw
    exact ⟨⟨a, by omega⟩, ⟨(), hc a (by simp)⟩,
      ⟨⟨xs, fun hm => hp (by simp [hm]), by change xs.sum = n - a; omega⟩,
        fun d h => hc d (by simp [h])⟩⟩

private def allowedJoin {s t n : ℕ} {k : ℤ} :
    AllowedHead s t k n → Allowed s t k n
  | ⟨w, h, c⟩ => by
    refine ⟨⟨w.val :: c.val.blocks, ?_, ?_⟩, ?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact allowed_pos h.property
      · exact c.val.blocks_pos hd
    · simp only [List.sum_cons, Composition.blocks_sum]
      have := w.isLt
      omega
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact h.property
      · exact c.property d hd

private def allowedHeadEquiv {s t n : ℕ} {k : ℤ} (hn : 0 < n) :
    Allowed s t k n ≃ AllowedHead s t k n where
  toFun := allowedSplit hn
  invFun := allowedJoin
  left_inv := by
    rintro ⟨⟨xs, hp, hw⟩, hc⟩
    rcases xs with _ | ⟨a, xs⟩
    · simp at hw
      omega
    · rfl
  right_inv := by
    rintro ⟨w, ⟨⟨⟨⟩, hw⟩, c⟩⟩
    rfl

private noncomputable def partIndicator (s t : ℕ) (k : ℤ) (w : ℕ) : ℕ := by
  classical
  exact if IsAllowedPart s t k w then 1 else 0

private theorem card_partChoice (s t : ℕ) (k : ℤ) (w : ℕ) :
    Nat.card (PartChoice s t k w) = partIndicator s t k w := by
  classical
  rw [partIndicator]
  split
  · rename_i h
    let : Unique (PartChoice s t k w) := ⟨⟨⟨(), h⟩⟩, fun _ => Subsingleton.elim _ _⟩
    exact Nat.card_unique
  · rename_i h
    let : IsEmpty (PartChoice s t k w) := ⟨fun x => h x.property⟩
    exact Nat.card_of_isEmpty

private theorem natCard_allowed {s t n : ℕ} {k : ℤ} (hs : 0 < s) (ht : 0 < t) :
    Nat.card (Allowed s t k n) = count s t k n :=
  (Nat.card_congr (allowedEquiv hs ht)).symm.trans Nat.card_eq_fintype_card

private theorem count_by_part {s t n : ℕ} {k : ℤ} (hs : 0 < s) (ht : 0 < t) (hn : 0 < n) :
    count s t k n =
      ∑ w ∈ Finset.range (n + 1), partIndicator s t k w * count s t k (n - w) := by
  rw [← natCard_allowed hs ht, Nat.card_congr (allowedHeadEquiv hn), Nat.card_sigma]
  simp only [Nat.card_prod, card_partChoice, natCard_allowed hs ht]
  exact Fin.sum_univ_eq_sum_range
    (fun w => partIndicator s t k w * count s t k (n - w)) (n + 1)

open PowerSeries

private noncomputable def partSeries (s t : ℕ) (k : ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => partIndicator s t k n

private noncomputable def countSeries (s t : ℕ) (k : ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => count s t k n

private theorem series_by_part {s t : ℕ} {k : ℤ} (hs : 0 < s) (ht : 0 < t) :
    countSeries s t k = 1 + partSeries s t k * countSeries s t k := by
  ext n
  simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_mul,
    partSeries, countSeries, PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  by_cases hn : n = 0
  · subst n
    have h : ¬ IsAllowedPart s t k 0 := fun h => (Nat.lt_irrefl 0) (allowed_pos h)
    simp [count_zero, partIndicator, h]
  · rw [ite_eq_right hn, zero_add]
    exact_mod_cast count_by_part hs ht (Nat.pos_of_ne_zero hn)

private noncomputable def geometric (L : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if L ∣ n then 1 else 0

private theorem geometric_mul {L : ℕ} (hL : 0 < L) :
    (1 - X ^ L) * geometric L = 1 := by
  ext n
  simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul',
    geometric, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hn : n < L
  · rw [ite_eq_right (by omega : ¬ L ≤ n), sub_zero]
    have hiff : L ∣ n ↔ n = 0 :=
      ⟨fun h => Nat.eq_zero_of_dvd_of_lt h hn, fun h => h.symm ▸ dvd_zero L⟩
    simp [hiff]
  · have hle : L ≤ n := by omega
    have e : L ∣ n - L ↔ L ∣ n := by
      conv_rhs => rw [← Nat.sub_add_cancel hle]
      exact Nat.dvd_add_iff_left (dvd_refl L)
    simp [hle, e, show n ≠ 0 by omega]

private theorem sum_indicator {m : ℕ} (p : ℕ → Prop) [DecidablePred p]
    (huniq : ∀ i < m, ∀ j < m, p i → p j → i = j) :
    (∑ i ∈ Finset.range m, if p i then (1 : ℤ) else 0) =
      if ∃ i < m, p i then 1 else 0 := by
  by_cases h : ∃ i < m, p i
  · obtain ⟨i, hi, hpi⟩ := h
    rw [ite_eq_left (show ∃ i < m, p i from ⟨i, hi, hpi⟩)]
    rw [Finset.sum_eq_single i]
    · exact ite_eq_left hpi
    · intro j hj hne
      exact ite_eq_right (fun hpj => hne (huniq j (Finset.mem_range.mp hj) i hi hpj hpi))
    · exact fun h => (h (Finset.mem_range.mpr hi)).elim
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun i hi =>
      ite_eq_right (fun hpi => h ⟨i, Finset.mem_range.mp hi, hpi⟩)

private noncomputable def initialPolynomial (B : ℕ) : PowerSeries ℤ :=
  ∑ j ∈ Finset.range (B + 1), X ^ (j + 1)

private noncomputable def progressionPolynomial (s t : ℕ) (k : ℤ) : PowerSeries ℤ :=
  ∑ i ∈ Finset.range s, X ^ firstInProgression s t k (i + 1)

private theorem coeff_initial (B n : ℕ) :
    coeff n (initialPolynomial B) = if 1 ≤ n ∧ n ≤ B + 1 then 1 else 0 := by
  simp only [initialPolynomial, map_sum, PowerSeries.coeff_X_pow]
  rw [sum_indicator (fun i => n = i + 1) (fun i _ j _ h₁ h₂ => by omega)]
  have H : (∃ i < B + 1, n = i + 1) ↔ 1 ≤ n ∧ n ≤ B + 1 := by
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · exact fun h => ⟨n - 1, by omega, by omega⟩
  simp only [H]

open scoped Classical in
private theorem coeff_progression {s t n : ℕ} {k : ℤ} (hs : 0 < s) (ht : 0 < t) :
    coeff n (progressionPolynomial s t k * geometric (s + t)) =
      if ∃ r q : ℕ, 1 ≤ r ∧ r ≤ s ∧ n = firstInProgression s t k r + q * (s + t)
      then 1 else 0 := by
  classical
  let d := fun i => firstInProgression s t k (i + 1)
  have hterm (i : ℕ) :
      coeff n (X ^ d i * geometric (s + t)) =
        if ∃ q : ℕ, n = d i + q * (s + t) then 1 else 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    simp only [geometric, PowerSeries.coeff_mk]
    by_cases h : d i ≤ n
    · rw [ite_eq_left h]
      have e : s + t ∣ n - d i ↔ ∃ q : ℕ, n = d i + q * (s + t) := by
        constructor
        · rintro ⟨q, hq⟩
          exact ⟨q, by rw [Nat.mul_comm q, ← hq]; omega⟩
        · rintro ⟨q, hq⟩
          refine ⟨q, ?_⟩
          rw [Nat.mul_comm (s + t), hq]
          omega
      simp [e]
    · rw [ite_eq_right h]
      exact (ite_eq_right (show ¬ ∃ q : ℕ, n = d i + q * (s + t) from
        fun ⟨_, he⟩ => h (by omega))).symm
  unfold progressionPolynomial
  rw [Finset.sum_mul, map_sum]
  change (∑ i ∈ Finset.range s, coeff n (X ^ d i * geometric (s + t))) = _
  simp_rw [hterm]
  rw [sum_indicator (fun i => ∃ q : ℕ, n = d i + q * (s + t))]
  · have H : (∃ i < s, ∃ q : ℕ, n = d i + q * (s + t)) ↔
          ∃ r q : ℕ, 1 ≤ r ∧ r ≤ s ∧ n = firstInProgression s t k r + q * (s + t) := by
      constructor
      · exact fun ⟨i, hi, q, hq⟩ => ⟨i + 1, q, by omega, by omega, hq⟩
      · rintro ⟨r, q, hr, hrs, he⟩
        exact ⟨r - 1, by omega, q, by simpa [d, Nat.sub_add_cancel hr] using he⟩
    simp only [H]
  · rintro i hi j hj ⟨p, hp⟩ ⟨q, hq⟩
    have e : i + 1 = j + 1 :=
      progression_unique hs ht (by omega) (by omega) (by omega) (by omega) (hp.symm.trans hq)
    omega

private theorem part_series_formula {s t : ℕ} {k : ℤ} (hs : 0 < s) (ht : 0 < t) :
    partSeries s t k = initialPolynomial (cutoff s t k) +
      progressionPolynomial s t k * geometric (s + t) := by
  ext n
  rw [map_add, coeff_initial, coeff_progression hs ht]
  by_cases h₁ : 1 ≤ n ∧ n ≤ cutoff s t k + 1 <;>
    by_cases h₂ : ∃ r q : ℕ, 1 ≤ r ∧ r ≤ s ∧ n = firstInProgression s t k r + q * (s + t)
  · obtain ⟨r, q, hr, _, he⟩ := h₂
    have hgt := progression_above_cutoff (s := s) (t := t) (k := k) (q := q) (by omega : 0 < r)
    omega
  · have h : IsAllowedPart s t k n := Or.inl h₁
    simp only [partSeries, PowerSeries.coeff_mk, partIndicator, ite_eq_left h, ite_eq_left h₁,
      ite_eq_right h₂, Nat.cast_one, add_zero]
  · have h : IsAllowedPart s t k n := Or.inr h₂
    simp only [partSeries, PowerSeries.coeff_mk, partIndicator, ite_eq_left h, ite_eq_right h₁,
      ite_eq_left h₂, Nat.cast_one, zero_add]
  · have h : ¬ IsAllowedPart s t k n := fun hp => hp.elim h₁ h₂
    simp only [partSeries, PowerSeries.coeff_mk, partIndicator, ite_eq_right h, ite_eq_right h₁,
      ite_eq_right h₂, Nat.cast_zero, add_zero]

private def progressionExponent (s t : ℕ) (k : ℤ) (r : ℕ) : ℕ :=
  let b := cutoff s t k + r
  ((b : ℤ) + ((t : ℤ) * b + k) / s + 1).toNat

private theorem progressionExponent_eq {s t r : ℕ} {k : ℤ} (hs : 0 < s) (ht : 0 < t)
    (hr : 0 < r) : progressionExponent s t k r = firstInProgression s t k r := by
  have h := congrArg Int.toNat (firstInProgression_formula (k := k) hs ht hr)
  simpa only [progressionExponent, Nat.cast_add, Int.toNat_natCast] using h.symm

/-- The explicit denominator of the affine scaled Arndt composition series. -/
noncomputable def denominator (s t : ℕ) (k : ℤ) : PowerSeries ℤ :=
  (1 - X ^ (s + t)) * (1 - initialPolynomial (cutoff s t k)) -
    ∑ i ∈ Finset.range s, X ^ progressionExponent s t k (i + 1)

private theorem denominator_eq {s t : ℕ} {k : ℤ} (hs : 0 < s) (ht : 0 < t) :
    denominator s t k =
      (1 - X ^ (s + t)) * (1 - initialPolynomial (cutoff s t k)) -
        progressionPolynomial s t k := by
  unfold denominator progressionPolynomial
  simp_rw [progressionExponent_eq hs ht (Nat.succ_pos _)]

/-- The exact rational series, as a denominator-cleared identity over the integers. -/
private theorem rational_identity {s t : ℕ} {k : ℤ} (hs : 0 < s) (ht : 0 < t) :
    denominator s t k * countSeries s t k = 1 - X ^ (s + t) := by
  have hgeo := geometric_mul (show 0 < s + t by omega)
  have hden : denominator s t k = (1 - X ^ (s + t)) * (1 - partSeries s t k) := by
    rw [part_series_formula hs ht, denominator_eq hs ht]
    calc
      _ = (1 - X ^ (s + t)) * (1 - initialPolynomial (cutoff s t k)) -
          progressionPolynomial s t k * ((1 - X ^ (s + t)) * geometric (s + t)) := by
        rw [hgeo, mul_one]
      _ = _ := by ring
  have hsingle : (1 - partSeries s t k) * countSeries s t k = 1 := by
    linear_combination series_by_part hs ht
  rw [hden, mul_assoc, hsingle, mul_one]

private theorem denominator_constant {s t : ℕ} {k : ℤ} (hs : 0 < s) (ht : 0 < t) :
    constantCoeff (denominator s t k) = 1 := by
  simp only [denominator_eq hs ht, map_sub, map_mul, map_one, ← coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_X_pow, coeff_initial, progressionPolynomial, map_sum]
  have hst : 0 ≠ s + t := by omega
  have hpos (i : ℕ) : 0 ≠ firstInProgression s t k (i + 1) := by
    unfold firstInProgression marker minimumFirst
    omega
  simp [hst, hpos]

/-- The rational expression with the denominator inverted at its constant coefficient 1. -/
private theorem rational_formula {s t : ℕ} {k : ℤ} (hs : 0 < s) (ht : 0 < t) :
    countSeries s t k = (1 - X ^ (s + t)) * invOfUnit (denominator s t k) 1 := by
  have h := PowerSeries.invOfUnit_mul (denominator s t k) (1 : ℤˣ)
    (by simpa using denominator_constant (k := k) hs ht)
  calc
    countSeries s t k =
        (invOfUnit (denominator s t k) 1 * denominator s t k) * countSeries s t k := by
      rw [h, one_mul]
    _ = _ := by rw [mul_assoc, rational_identity hs ht, mul_comm]

/-- The coefficient of the explicit rational expression counts the source compositions. -/
theorem count_eq_coefficient {s t : ℕ} {k : ℤ} (hs : 0 < s) (ht : 0 < t) (n : ℕ) :
    (count s t k n : ℤ) =
      coeff n ((1 - X ^ (s + t)) * invOfUnit (denominator s t k) 1) := by
  rw [← rational_formula hs ht, countSeries, PowerSeries.coeff_mk]

end D5.S3.Combinatorics.Compositions.AffineScaledArndt
